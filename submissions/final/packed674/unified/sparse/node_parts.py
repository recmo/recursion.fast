"""Split independent inner-node soundness proofs before broad bundling.

The plan and decoding facts are common to three proofs. The signature and
typed circuit proofs, the plan walker, and the opening algebra can then
build independently. Keep the final replay and KS exports in their original
module. Rename private references at their use sites, preserving visibility.
"""

import argparse
import hashlib
from pathlib import Path
import re

from prune_profiles import resolve


NODE = "Lvm6Inner4Node"
NS = "Lvm6.Inner4Ary.Node"
PRIVATE = re.compile(r"^private (?:noncomputable )?(?:def|theorem|abbrev|lemma|structure) ([\w']+)", re.M)
OPEN = re.compile(rf"^(open private {re.escape(NS)}\.([\w']+) from ){NODE}$", re.M)
# Half-open, one-based source spans. The checksum guards each cut.
BASE, SIG, WALK, HAR = ("InnerNode" + suffix for suffix in ("Plan", "Circuit", "Walk", "Opening"))
PARTS = {
    BASE: (("Lvm6Inner4SpD8Sound",), [(518, 1186), (1986, 2609)]),
    SIG: ((BASE, "Lvm6Inner4Whir4Ext"), [(59, 518), (1186, 1986), (6759, 8009)]),
    WALK: ((BASE,), [(2609, 4389)]),
    HAR: ((BASE, "Lvm6Inner4Whir4Ext"), [(4389, 5686), (8009, 8427)]),
    NODE: ((SIG, WALK, HAR), [(5686, 6759), (8427, 9947)]),
}


def stage(root):
    lean = root / "lean"
    source = (lean / (NODE + ".lean")).read_bytes()
    if hashlib.sha256(source).hexdigest() != "ef31d921a869c542512acc617989bcb380701ca852e683fe62cbb22caa291724":
        raise ValueError("review the changed node source before splitting")
    lines = source.decode().splitlines(keepends=True)
    order = sorted(i for _, spans in PARTS.values() for a, b in spans for i in range(a, b))
    if order != list(range(59, len(lines) + 1)):
        raise ValueError("node split must cover each declaration once")
    bodies = {name: "".join("".join(lines[a-1:b-1]) for a, b in spans)
              for name, (_, spans) in PARTS.items()}
    for name in ("openPart2Inner4", "spCorePartD8"):
        text = bodies[NODE]
        start = text.index("\n", text.index(f"def {name} : List Item4 :=")) + 1
        end = text.index("\n\n", start)
        bodies[NODE] = text[:start] + "  " + resolve(text[start:end]) + text[end:]
    # The invariant and final walk use this same right-associated schedule.
    # Reuse its body directly instead of elaborating the 12 chunks twice.
    text = bodies[NODE]
    a = text.index("  have hInv : Inv4 P os L ws wO")
    b = text.index("  -- Step 1: L0", a)
    text = text[:a] + "  have hInv := hInvO\n  unfold openPart2Inner4 at hInv\n" + text[b:]
    a = text.index("  · have hEqO : openPart2Inner4")
    b = text.index("    have hSing", a)
    text = text[:a] + "  · unfold openPart2Inner4\n" + text[b:]
    bodies[NODE] = text.replace("    rw [hEqO]\n", "")

    owner = {x: m for m, text in bodies.items() for x in PRIVATE.findall(text)}
    edits = {}
    for module in lean.glob("*.lean"):
        if module.stem in PARTS:
            if module.stem != NODE:
                raise ValueError(f"module already present: {module}")
            continue
        text = module.read_text()
        if f"from {NODE}" not in text:
            continue
        new = OPEN.sub(lambda m: m[1] + owner[m[2]], text)
        if new.count(f"from {NODE}") != sum(owner[x] == NODE for _, x in OPEN.findall(text)):
            raise ValueError(f"unrecognized private access in {module}")
        if module.stem == "TerminalWire":
            new = new.replace(f"import {NODE}\n", f"import {SIG}\n")
        if new != text:
            edits[module] = new

    for name, (deps, _) in PARTS.items():
        text = bodies[name]
        header = "".join(f"import {d}\n" for d in deps)
        if name == NODE:
            header = "".join(lines[:14]) + header
        words = set(re.findall(r"[\w']+", re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)))
        private = []
        for origin in PARTS:
            if origin == name:
                continue
            names = [x for x in sorted(owner.keys() & words) if owner[x] == origin]
            if names:
                private.append(f"open private {' '.join(names)} from {origin}\n")
        if private:
            header += "import Batteries.Tactic.OpenPrivate\n"
        header += "\n" + "".join(lines[43:58]) + "".join(private) + "\n"
        if name in (BASE, WALK):
            # Neither proof uses the WHIR extractor or the typed soundness proof.
            # Start the plan as soon as the sponge semantics are available.
            header = header.replace(" Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext", "")
        footer = "" if name == NODE else f"\nend {NS}\n"
        edits[lean / (name + ".lean")] = header + text + footer
    for module, text in edits.items():
        module.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    stage(parser.parse_args().stage)

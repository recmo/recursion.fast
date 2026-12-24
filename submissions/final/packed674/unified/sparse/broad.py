"""Coalesce short, consecutive proof modules before the normal sparse bundle.

Run `python3 -B broad.py ROWS OUT` and pass OUT to bundle.py. Only an
ancestor and its own direct child may share a file. Other users of the parent
see the child’s declarations too. Keep conflicting namespaces separate.
"""
import argparse
from pathlib import Path
import re
import shutil
import tempfile

from bundle import DECL, IMPORT, OPEN, PRIVATE, ancestors, check_sizes, depths, graph


PROOF = re.compile(r"^(?:Lvm|Bipartite|Compact|Short|Combined|Projected|Subfield|"
                   r"PackedBundle(?:0[012]\d\d|030[0-7]))")
UNSAFE = re.compile(r"^(?:module\b|prelude\b|public import\b|initialize\b|"
                    r"#(?:check|print|eval|reduce|guard|exit|synth)\b)", re.M)


def open_scopes(text):
    # Some sources rely on EOF to close an anonymous section. Keep those
    # files separate rather than injecting a synthetic 'end' into the proof.
    code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    starts = re.findall(r"^[ \t]*(?:(?:noncomputable[ \t]+)?section|namespace)\b", code, re.M)
    return len(starts) != len(re.findall(r"^[ \t]*end\b", code, re.M))


def external(texts, deps, order):
    refs = {}
    for m in order:
        direct = set(IMPORT.findall(texts[m])).difference(texts)
        refs[m] = direct.union(*(refs[d] for d in deps[m]))
    return refs


def partition(texts, deps, order, before, outside, cap):
    # Importing LvmDecideBase through PackedBundle0037 also brings Lvm.dot
    # and the FE reader into unrelated Nat and E proofs. Preserve its boundary.
    # KS6 also introduces K.FollowsQ to users of PackedBundle0200 that
    # open both K and QK and require QK.FollowsQ.
    fixed = {"LvmDecideBase", "PackedBundle0037", "Lvm6KS6"}
    for text in texts.values():
        fixed.update(OPEN.findall(text))
        fixed.update(re.findall(r"\b_private\.(\w+)\.", text))
    sizes = {m: len(t.encode()) for m, t in texts.items()}
    declared = {m: set(DECL.findall(t)) for m, t in texts.items()}
    private = {m: set(PRIVATE.findall(t)) for m, t in texts.items()}
    tails = {}
    for m in order:
        if (not PROOF.match(m) or m in fixed or sizes[m] >= cap or
                UNSAFE.search(texts[m]) or re.search(r"[0-9a-fA-F]{512}", texts[m]) or
                open_scopes(texts[m])):
            continue
        # A chain's last module is the only possible direct parent.
        chain = [m]
        for parent in deps[m]:
            if parent not in tails:
                continue
            part = tails[parent]
            if (len(part) >= 8 or sum(sizes[t] for t in part) + sizes[m] > cap or
                    outside[m] != outside[parent] or before[m] - {parent} != before[parent]):
                continue
            if any(private[m] & declared[t] or declared[m] & private[t] for t in part):
                continue
            chain = tails.pop(parent) + [m]
            break
        tails[m] = chain
    return {tail: chain for tail, chain in tails.items() if len(chain) > 1}


def broad(stage, out, *, cap=185000):
    src = stage / "lean"
    out.mkdir(parents=True, exist_ok=True)
    if (out / "lean").exists() or (out / "claim.json").exists():
        raise ValueError("use a fresh output directory or an entry containing only prover/")
    deps, order = graph(src)
    texts = {m: (src / f"{m}.lean").read_text() for m in order}
    # When zstepF is in the same file, simp can close the equality itself.
    # Run reflexivity only on any goals it leaves open.
    key = "Lvm6VPhiChkG"
    finish = "simp only [getD_map_snd, findKs_eq]\n    rfl"
    if key in texts:
        if texts[key].count(finish) != 1:
            raise ValueError("review the bundled zpassK_eq proof")
        texts[key] = texts[key].replace(finish, finish.replace("\n    ", " <;> "))
    before = ancestors(deps, order)
    outside = external(texts, deps, order)
    groups = partition(texts, deps, order, before, outside, cap)
    dest = {m: m for m in order}
    for tail, chain in groups.items():
        dest.update(dict.fromkeys(chain, tail))

    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        lean = Path(tmp) / "lean"
        lean.mkdir()
        for m in order:
            if dest[m] != m:
                continue
            if m not in groups:
                seen = set()

                def redirect(match):
                    target = dest.get(match[1], match[1])
                    if target in seen:
                        return ""
                    seen.add(target)
                    return "import " + target

                text = IMPORT.sub(redirect, texts[m])
            else:
                imports, sections = {}, []
                for part in groups[m]:
                    for ref in IMPORT.findall(texts[part]):
                        target = dest.get(ref, ref)
                        if target != m:
                            imports[target] = None
                    code = IMPORT.sub("", texts[part]).strip()
                    sections.append(f"section Broad{part}\n{code}\nend Broad{part}\n")
                text = "".join(f"import {ref}\n" for ref in imports) + "\n" + "\n".join(sections)
            (lean / f"{m}.lean").write_text(text)

        deps2, order2 = graph(lean)
        after = ancestors(deps2, order2)
        ext2 = external({m: (lean / f"{m}.lean").read_text() for m in order2}, deps2, order2)
        for m in order:
            expected = {dest[t] for t in before[m]} - {dest[m]}
            if after[dest[m]] != expected or ext2[dest[m]] != outside[m]:
                raise ValueError(f"prerequisites changed for {m}")
        claim = Path(tmp) / "claim.json"
        shutil.copyfile(stage / "claim.json", claim)
        check_sizes(lean, claim, out)
        print(f"{len(order)} → {len(order2)} modules, {len(groups)} proof chains")
        print("Solution depth", depths(deps, order)["Solution"], "→", depths(deps2, order2)["Solution"])
        for name, chain in groups.items():
            print(name, *chain)
        lean.rename(out / "lean")
        claim.rename(out / "claim.json")
    return groups


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cap", type=int, default=185000)
    broad(**vars(parser.parse_args()))

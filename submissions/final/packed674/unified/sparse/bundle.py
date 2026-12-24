"""Bundle contiguous stretches of the staged unary Lean dependency graph.

Run after sparse/assemble.py. Only lean/ and claim.json are written. As in
joint/bundle.py, an existing prover/ in the output is included in size checks.
"""
import argparse
from collections import defaultdict
from pathlib import Path
import re
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "joint"))
from release import graph, check_sizes

PREFIX = ("Joint", "Unified", "Terminal", "Sparse")
IMPORT = re.compile(r"^import[ \t]+([\w.]+)[ \t]*$", re.M)
OPEN = re.compile(r"^open private [\w.\s]+?\bfrom\s+([\w.]+)[ \t]*$", re.M)
PRIVATE = re.compile(r"\bprivate\s+(?:(?:noncomputable|partial|unsafe)\s+)*"
                     r"(?:def|lemma|theorem|instance|inductive|abbrev|structure|class)\s+([^\s:{(]+)")
DECL = re.compile(r"\b(?:def|lemma|theorem|instance|inductive|abbrev|structure|class)\s+([^\s:{(]+)")
UNSUPPORTED = re.compile(r"^(?:module\b|prelude\b|public import\b|initialize\b|#)", re.M)


def ancestors(deps, order):
    result = {}
    for m in order:
        result[m] = set(deps[m]).union(*(result[d] for d in deps[m]))
    return result


def partition(texts, deps, order, limit, cap, chains):
    # A private name is encoded with its defining module. Leave every
    # externally referenced private definition in its original module.
    fixed = {m for m in order if not m.startswith(PREFIX) or UNSUPPORTED.search(texts[m])}
    for text in texts.values():
        fixed.update(OPEN.findall(text))
        fixed.update(re.findall(r"\b_private\.(\w+)\.", text))
    fixed.intersection_update(order)
    closure = ancestors(deps, order)
    users = defaultdict(set)
    for m in reversed(order):
        for d in deps[m]:
            users[d].update({m} if m in fixed else users[m])

    # Never pull a later packed import into an earlier proof. Modules may
    # share a unit only when they have identical external prerequisites
    # and identical downstream entry points in the unbundled graph.
    lanes = defaultdict(list)
    for m in order:
        if m not in fixed:
            lanes[frozenset(closure[m] & fixed), frozenset(users[m])].append(m)

    units = []
    for lane in lanes.values():
        part, size, names, private = [], 0, set(), set()
        for m in lane:
            n = len(texts[m].encode())
            local = set(PRIVATE.findall(texts[m]))
            declared = set(DECL.findall(texts[m]))
            if part and (len(part) >= limit or size+n > cap or names & local or private & declared or
                         (chains and part[-1] not in closure[m])):
                units.append(part)
                part, size, names, private = [], 0, set(), set()
            part.append(m)
            size += n
            names.update(declared)
            private.update(local)
        if part:
            units.append(part)
    return fixed, closure, [unit for unit in units if len(unit) > 1]


def depths(deps, order):
    depth = {}
    for m in order:
        depth[m] = 1 + max((depth[d] for d in deps[m]), default=0)
    return depth


def bundle(stage, out, *, limit=8, cap=90000, chains=True):
    src = stage / "lean"
    out.mkdir(parents=True, exist_ok=True)
    if (out/"lean").exists() or (out/"claim.json").exists():
        raise ValueError("use a fresh output directory or an entry containing only prover/")
    if limit < 1 or cap < 1:
        raise ValueError("limits must be positive")
    deps, order = graph(src)
    texts = {m: (src/(m+".lean")).read_text() for m in order}
    fixed, before, units = partition(texts, deps, order, limit, cap, chains)
    grouped = {f"SparsePack{i:03}": part for i, part in enumerate(units)}
    if grouped.keys() & texts.keys():
        raise ValueError("source tree already contains development bundles")
    rename = {m: name for name, part in grouped.items() for m in part}

    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        dest = Path(tmp)/"lean"
        dest.mkdir()
        for m in order:
            if m in rename:
                continue
            seen = set()
            def redirect(match):
                if match[1] not in rename:
                    return match[0]
                mod = rename[match[1]]
                if mod in seen:
                    return ""
                seen.add(mod)
                return "import " + mod
            (dest/(m+".lean")).write_text(IMPORT.sub(redirect, texts[m]))
        for name, part in grouped.items():
            imports, body = {}, []
            for m in part:
                for ref in IMPORT.findall(texts[m]):
                    target = rename.get(ref, ref)
                    if target != name:
                        imports[target] = None
                code = IMPORT.sub("", texts[m]).strip()
                body.append(f"section Scope{m}\n{code}\nend Scope{m}\n")
            header = "".join(f"import {ref}\n" for ref in imports)
            (dest/(name+".lean")).write_text(header+"\n"+"\n".join(body))
        deps2, order2 = graph(dest)
        after = ancestors(deps2, order2)
        for m in order:
            if before[m] & fixed != after[rename.get(m, m)] & fixed:
                raise ValueError(f"changed an external prerequisite of {m}")
        claim = Path(tmp)/"claim.json"
        shutil.copyfile(stage/"claim.json", claim)
        check_sizes(dest, claim, out)
        print(f"{len(order)} → {len(order2)} modules, {len(rename)} files in {len(units)} bundles")
        d1, d2 = depths(deps, order), depths(deps2, order2)
        for anchor in ("PackedBundle0308", "PackedBundle0356", "Solution"):
            if anchor in fixed:
                print(f"{anchor} longest import chain {d1[anchor]} → {d2[anchor]}")
        for name, part in grouped.items():
            print(name, *part)
        dest.rename(out/"lean")
        claim.rename(out/"claim.json")
    return grouped


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--limit", type=int, default=8, help="maximum files per bundle")
    parser.add_argument("--cap", type=int, default=90000, help="maximum input bytes per bundle")
    parser.add_argument("--siblings", action="store_true", help="also group independent siblings")
    args = parser.parse_args()
    bundle(args.stage, args.out, limit=args.limit, cap=args.cap, chains=not args.siblings)

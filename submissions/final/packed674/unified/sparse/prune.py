"""Stage sparse Lean sources with a smaller extractor library and parallel band checks.

The original trial parameters, layer budgets, RawBand.check and kernel proofs
are retained. Only the integer grid endpoints used as certificates change.
"""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "joint"))
from release import graph, check_sizes


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"review the source ranges for {path.name} before pruning")
    return data.decode().splitlines(keepends=True)


def prune_index(path):
    lines = pinned(path, "2c797d6ad9fa3b4d3d4ad106374aea4f6780694a094c5880edc84ee0794c923e")
    # Inclusive source ranges. Remove the unused legacy P17 search, old
    # separator proofs and the superseded MCHG specification. Retain the
    # private lemmas opened by PackedBundle0303 and PackedBundle0320.
    cuts = [(2487, 2495), (2509, 2513), (2585, 2689), (2767, 2770),
            (2774, 2793), (2808, 3014), (3018, 3110), (3117, 3659), (4313, 4559)]
    for first, last in reversed(cuts):
        del lines[first-1:last]
    text = "".join(lines).replace("MCHG + P17", "MCHG")
    text = text.replace(lines[1], "").replace("legacy P17 (`lookTIR`), ", "")
    path.write_text(text.replace("of `lookTIR`, `lookSepDyn`, `lookMchgDyn`", "of `lookMchgDyn`"))


# Match PackedMixture.gridWeighted, including signed Euclidean division.
G, P, S = 2**30, 2**160, 2**48


def weighted(t, w, a, b, v, j, front):
    base, z, e = (G-j)*(P//G), P, t-2
    while e > 0:
        if e % 2:
            z = z*base//P
        base = base*base//P
        e //= 2
    c0, c1, c2 = (G-j)**2, t*j*(G-j), (t*(t-1)//2)*j*j
    pair = v*(G*G*P - (z+2*t)*(c0+c1))
    if front:
        coeff = -a*(c1+2*c2) - b*(c0+c1+c2) + v*c2
        star = a*t*j*G*P + b*G*G*P + min(z*coeff, (z+2*t)*coeff)
        pair = max(pair, star)
    return w*pair//(G*G*P)


def tighten(line):
    if not re.match(r"def band[012]_", line):
        return line
    head, old_front, old_rest = line.split("],[")
    d, h, b, lo, hi = map(int, head.split("⟨")[1].split(",")[:5])
    tests = [tuple(map(int, x.split(",")[2:7])) for x in re.findall(r"⟨(test[^⟩]+)⟩", head)]

    def endpoints(front, start, stop, old):
        # cellCheck's right side depends only on the left endpoint.
        # Pick the largest integer right endpoint allowed by its inequality.
        def bound(j):
            total = sum(weighted(*test, j, front) for test in tests)
            return (d + b*S*j*j//(G*G) + total)//((S-(h if front else 0))*(S//G))

        original = list(map(int, old.split("]")[0].split(",")))
        if original[-1] != stop or any(y > bound(x) for x, y in zip([start]+original, original)):
            raise ValueError("arithmetic disagrees with a certified source cell")
        new = []
        j = start
        while j < stop and len(new) < len(original):
            right = min(stop, bound(j))
            if right <= j:
                return original
            new.append(right)
            j = right
        return new if new and j == stop and len(new) < len(original) else original

    return f"{head}],{endpoints(True, lo, G, old_front)},{endpoints(False, 0, hi, old_rest)}⟩\n"


def split_bands(path):
    lines = pinned(path, "6bc360bc5a272202998585651386078ef1395c7978640d2dfd28b68ac27f576e")
    # Keep the cheap common chain and coverage lemmas in the aggregator.
    imports, covers = [], []
    for i, (start, end) in enumerate(((33, 129), (130, 226), (227, 328))):
        name = f"PackedBandLayer{i}"
        module = path.with_name(name + ".lean")
        imports.append(f"import {name}\n")
        covers.append(lines[end-1])
        checks = lines[329+6*i:334+6*i]
        with module.open("x") as out:
            out.writelines(lines[:5])
            out.writelines(map(tighten, lines[start-1:end-1]))
            out.writelines(checks)
            out.write(lines[-1])
    path.write_text("".join(imports + lines[1:32] + covers + lines[-1:]))


def prune(stage, out):
    out.mkdir(parents=True, exist_ok=True)
    if (out/"lean").exists() or (out/"claim.json").exists():
        raise ValueError("expected fresh output directory")
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        dest = Path(tmp)/"lean"
        shutil.copytree(stage/"lean", dest)
        prune_index(dest/"BipartiteIndex.lean")
        split_bands(dest/"PackedBands.lean")
        graph(dest)
        claim = Path(tmp)/"claim.json"
        shutil.copyfile(stage/"claim.json", claim)
        check_sizes(dest, claim, out)
        dest.rename(out/"lean")
        claim.rename(out/"claim.json")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    prune(**vars(parser.parse_args()))

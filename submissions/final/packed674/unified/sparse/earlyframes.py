"""Move independent extractor proofs off the late packed import chain.

Run on an unbundled staged entry before bundle.py. The enclosing modules
re-export each extracted section, so their consumers keep the same imports.
"""
import argparse
from pathlib import Path


# (enclosing module, section and new module name, direct dependencies)
FRAMES = (
    ("PackedBundle0320", "PackedExtInitFrame", ("BipartiteIndex", "Batteries.Tactic.OpenPrivate")),
    ("PackedBundle0331", "PackedExtChainBits", ("ShortFrontBMachine", "Lvm6XFront")),
    ("PackedBundle0338", "PackedExtChainSlots", ("PackedExtChainBits", "PackedExtChainDense")),
)


def extract(text, name, imports):
    start = f"section Scope{name}\n"
    stop = f"end Scope{name}\n"
    if text.count(start) != 1 or text.count(stop) != 1:
        raise ValueError(f"expected exactly one section Scope{name}")
    before, body = text.split(start)
    section, after = body.split(stop)
    if name == "PackedExtChainBits":
        # The smaller import closure no longer normalizes the empty sum
        # implicitly in getLE64_total. Make those two reductions explicit.
        old = "[Finset.sum_range_succ,Nat.add_zero,he,getLE64Nat]"
        new = "[Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,Nat.add_zero,he,getLE64Nat]"
        if section.count(old) != 1:
            raise ValueError("unexpected getLE64_total normalization")
        section = section.replace(old, new)
    header = "".join(f"import {m}\n" for m in imports)
    return (f"import {name}\n" + before + after,
            header + "\n" + start + section + stop)


def earlyframes(stage):
    lean = stage / "lean"
    changes = {}
    for parent, name, imports in FRAMES:
        src, dst = lean / f"{parent}.lean", lean / f"{name}.lean"
        if dst.exists():
            raise FileExistsError(dst)
        changes[src], changes[dst] = extract(src.read_text(), name, imports)
    for path, text in changes.items():
        path.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    earlyframes(parser.parse_args().stage)

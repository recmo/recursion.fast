"""Prove the two lane offsets arithmetically before applying dec4.

Using congr on the decoded BitVec can unfold the entire descent. Rewriting
only the index leaves the decoder opaque and the theorem unchanged.
"""
from pathlib import Path
import sys


def lane_index(stage):
    path = stage / "lean/Lvm6Inner4XDesc.lean"
    source = path.read_text()
    old = "congr 2; simp only [stride4] at hj14 ⊢; omega"
    for column, block in ((21, 10), (23, 11)):
        marker = f"hCols {column} (by decide) (j - stride4)"
        if source.count(marker) != 1:
            raise ValueError(f"expected a single lane {column} read")
        before, after = source.split(marker)
        line, proof, rest = after.split("\n", 2)
        if proof.strip() != old:
            raise ValueError(f"unexpected lane {column} equation")
        new = (f"rw [show {column} * stride4 + (j - stride4) = 2 ^ 15 * {block} + j "
               "by simp only [stride4] at hj14 ⊢; omega]")
        source = before + marker + line + "\n" + proof.replace(old, new) + "\n" + rest
    path.write_text(source)


if __name__ == "__main__":
    lane_index(Path(sys.argv[1]))

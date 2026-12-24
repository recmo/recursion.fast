"""Use the full Issued.bounded per-query allowance on opening draws.

Apply after the Lean schedule is generated. This pass only changes the
intermediate upper bound. The price is still proved by total_limit with
the real thresholds and then charged by the existing draw_cost proof.
"""
from pathlib import Path
import sys


def rewrite(text):
    start = "section ScopePackedDrawPrice\n"
    end = "end ScopePackedDrawPrice\n"
    prefix, tail = text.split(start)
    section, suffix = tail.split(end)
    if (section.count("512") != 3 or section.count("512 * 2^256") != 2 or
            section.count("(512 : ℝ≥0)") != 1 or "apply Issued.bounded hq" not in section):
        raise ValueError("review changed opening price obligations")
    return prefix + start + section.replace("512", "1895") + end + suffix


def stage(root):
    path = Path(root) / "lean/PackedBundle0343.lean"
    path.write_text(rewrite(path.read_text()))


if __name__ == "__main__":
    stage(sys.argv[1])

"""Recompute the original trial mass and log bounds at the shorter degree."""

import re, math
from fractions import Fraction as F
import check as c


def log(v):
    a = v.numerator.bit_length() - v.denominator.bit_length()
    if v < F(2) ** a:
        a -= 1
    return c.lower(int(v * F(2) ** (100 - a)), max(a, 0), max(0, -a))


def make(k, lines=None):
    out = []
    for line in (open("grid.txt") if lines is None else lines):
        if not line.startswith("def test"):
            continue
        t = int(line.split("⟨")[1].split(",")[0])
        rows = [tuple(map(int, x.split(","))) for x in re.findall(r"⟨([0-9,]+)⟩", line)]
        z, x, g, r = (F(a, b + 1) for a, b in rows[:4])
        mass = (
            1
            + math.comb(t, 2) * z * (x + F(k - 1, 2**64))
            + g * ((1 + r) ** t - 1 - t * r - math.comb(t, 2) * r * r)
        )
        a, b, v, lx, lu = map(log, (r / x, g * x, 1 + z, x, 1 / mass))
        out.append((t, 1, a, b, v, max(a, v, 3 * a + b - v), lx, lu))
    return out

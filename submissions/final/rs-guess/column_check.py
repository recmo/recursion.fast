"""Replay both saved covers with exact arithmetic, including width transitions."""

from fractions import Fraction as F
from math import ceil
import json
from pathlib import Path
import check as c
from column_trials import make

if not __debug__:
    raise RuntimeError("Enable assertions")

for cols, k, m, last, cut, power in [
    (13, 26630, 107500, 40, 460, 11),
    (14, 24838, 100068, 20, 225, 10),
]:
    c.k, c.d = k, k - 1
    r = ceil(F(c.n * k, m))
    assert r >= last * k and k <= m
    trials = make(k)
    data = json.loads(Path(f"columns{cols}.json").read_text())
    # F(v)/F(w) for v <= w gains each breakpoint factor once w
    # crosses its cutoff. If v is below the breakpoint, use the
    # previous clipping allowance times (breakpoint / cutoff)^exponent.
    loss = {}
    for p in (4, 6, 9, power):
        loss[p] = ceil((F(p**p, (p + 1) ** (p + 1)) + F(1, k)) * 10**6)
    for p, q, b, start in [(4, 6, 3, 37), (6, 9, 7, 82), (9, power, last, cut)]:
        assert loss[p] * F(b * k, start * k // 10) ** (q - p) <= loss[q]
    count = 0
    low = k
    for (end, p), rows in zip(
        [(14, 4), (20, 4), (26, 4), (37, 4), (60, 6), (82, 6), (cut, 9), (3400, power)],
        data,
        strict=True,
    ):
        W = min(c.n, end * k // 10)
        N = (
            (2**65 + 1)
            * low**5
            * max(3 * k, low) ** 2
            * max(7 * k, low) ** 3
            * max(last * k, low) ** (power - 9)
            // r ** (power + 1)
        )
        assert 0 < len(rows) <= 64 and N > 0
        pos = 0
        for H, B, J, l, h, terms in rows:
            assert H <= 0 <= min(B, J) and pos == l < h <= c.G and terms
            tests = []
            for i, w in terms:
                t, _, a, b, v, K, lx, lu = trials[i]
                assert (
                    w > 0
                    and 3 <= t <= N
                    and b <= 0
                    and min(a, v) >= 0
                    and K >= 3 * c.S // 2
                )
                tests.append((t, w, a, b, v, K, lx, lu))
            assert c.check(
                (H, B, l, h, tests), m, 3 * c.S // 2, N, loss[p], width=W, J=J
            )
            pos = h
        assert pos == c.G
        low = W
        count += len(rows)
    assert low == c.n and count <= 256
    print(cols, m, count, "bands passed")

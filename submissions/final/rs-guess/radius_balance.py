"""Exact endpoint and polynomial checks for the scalar sampling dichotomy."""

from fractions import Fraction as R
from math import comb, factorial

from radius_arithmetic import positive
from radius_pivot import COVER, LAYERS, START, lower, prices, up

BITS = 47
# Quadratic B,D,A, moment excess, line height, slope, TV in thousandths,
# target rate and dimension floor.
ROWS = (
    (1100, 284, 2840, 219, 906, 945, 153, 118, 160905),
    (980, 294, 2240, 161, 858, 905, 107, R(23, 2), 78808),
    (895, 306, 1857, 55, 829, 880, 37, R(55, 100), 25293),
)


def minorant(poly, end):
    # (1 - poly(x)) * sum_{i=0}^20 x^i/i! - (1+x).
    diff = [1 - poly[0], *(-x for x in poly[1:])]
    coeff = [
        sum(v / factorial(i - j) for j, v in enumerate(diff) if 0 <= i - j <= 20)
        - int(i <= 1)
        for i in range(20 + len(diff))
    ]
    assert end > 3
    for l, r in [(0, 1), (1, 3), (3, end)]:
        positive(coeff, R(l), R(r))


def check(layer, start, cover, row, gap, group):
    n, k, m = layer
    B, D, A, excess, height, slope, tv, rate, goal = row
    a = R((start - 1) * m, n)
    target = R(cover + 1, 1000)
    # Total cost of the greedy steps, by the two telescoping sums.
    d = (n - 1) // m
    assert 0 < d < start and d * m < n <= (d + 1) * m
    # Multiply by n**start to keep the powers integral.
    full = n**start
    coverage = full - (n + (start - 1) * m) * (n - m) ** (start - 1)
    cost = coverage + d * m * (n - m) ** (d - 1) * n ** (start - d)
    assert 1000 * coverage - gap * cost >= (cover + 1) * full
    minorant([R(-D, A), R(B, A), R(-100, A)], R(B, 200))
    minorant([R(height - slope, 1000), R(slope, 1000) / a], a)
    assert R(138, 100) < B / (200 * a) < R(143, 100)
    assert (B * a - D - 100 * a**2 * (1 + R(excess, 1000))) / A >= target
    assert height - slope * R(tv, 1000) >= 1000 * target

    # Clipped intersections. L = ceil(b*T*p), b = B/(200*a).
    T, L, triples = group
    assert T == up(8000 * n, excess * m) < 2**BITS
    assert L == up(B * T, 200 * (start - 1)) > 2
    assert triples == 1 + m // (L - 2)
    assert 7 * n + (1 + R(excess, 8000)) * (T - 1) * m <= (1 + R(excess, 1000)) * T * m

    w = m - k
    last = up(2 * n, w)
    assert comb(last, 2) * 4096 < 2**BITS and last < 2**BITS
    assert start * m < 8 * n and last < 2**17
    credit = R(BITS, w + 1)
    for t in (start, last):
        sites = (t - 1) * w + k - n
        assert sites >= R(cover * n, 1000)
        if t == start:
            sites = R(cover * n, 1000)
        K = (t - 1) * k
        A, B, empty = prices(k, t)
        assert 0 < B - credit < 64
        score = A * sites - B * K + empty * n + credit * (2 * sites + K - t * (k - 1))
        assert score > 64 * rate * t + 360
        if t == start:
            assert (64 - lower(R(t, 3)) + credit) * (goal - 1) < 64 * rate * t
    print(m, "dimension >=", goal, "prefix gap per mille", gap, "group bounds", group)
    return last - start + 1


if __name__ == "__main__":
    groups = ((10853, 51, 919), (81924, 71, 47), (1657828, 204, 2))
    cases = zip(LAYERS, START, COVER, ROWS, (114, 79, 27), groups, strict=True)
    assert sum(check(*args) for args in cases) < 2**17

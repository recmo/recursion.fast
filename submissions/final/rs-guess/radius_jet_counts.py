"""Directed rational checks for the six experiments in RadiusJetCounts.md."""

from fractions import Fraction as R
from math import comb

from radius_arithmetic import U, log, up
from radius_harmonic import LAYERS, Q, upper_log


def check(layer, t, coverage, h, percent, distinct):
    n, k, m = layer
    j = up(k, h)
    assert 1 <= j < m
    # A and B rounded down, total cost rounded up.
    A = R(log(Q, 2 * j * comb(t, 2)), U)
    B = R(j, m) * R(log(Q * (m - j + 1), j * n), U)
    cost = n + upper_log(Q, j) * j * (t - 1) + t * upper_log(j + 1) + 310
    assert 0 < B < A
    # Endpoints of the chord for L <= j and L >= j.
    assert R(log(Q, j * n), U) >= B

    threshold = (cost - B * (t * m - n)) / (A - B) / n
    assert threshold < (R(47, 100) if h == 4 else R(23, 100))
    assert (coverage - threshold) * (A - B) * n > A * t * m * R(percent, 100)
    if distinct:
        assert coverage * n - cost / A > R(distinct, 100) * n
    print(
        k,
        "order",
        h,
        "coverage threshold below",
        up(10000 * threshold.numerator, threshold.denominator),
        "/ 10000",
    )


if __name__ == "__main__":
    rows = [(1180, 760, 6, 12, 28), (5690, 760, 7, 14, 34), (36500, 795, 8, 16, 39)]
    for layer, (t, level, four, eight, distinct) in zip(LAYERS, rows, strict=True):
        check(layer, t, R(level, 1000), 4, four, 0)
        check(layer, t, R(level, 1000), 8, eight, distinct)

    # k, m for this call are the reduced degree and retained mark count.
    from radius_width import verify

    widths = [
        [
            (4, 41000, 10, 4800, 5300, 115, 5, 96),
            (8, 22500, 10, 4800, 10600, 120, 5, 106),
        ],
        [
            (4, 3170, R(11, 2), 20000, 29500, 130, 7, 74),
            (8, 1740, 5, 40000, 59000, 125, 7, 74),
        ],
        [(8, 138, 6, 180000, 260000, 110, 8, 104)],
    ]
    trials = 0
    for (n, k, m), cases in zip(LAYERS, widths, strict=True):
        for h, w, u, C, T, g, z, b in cases:
            j = up(k, h)
            verify(n, j, w, j, h, R(u), b, C, T, R(g, 100), z, short_only=True)
            trials += T - 1
    assert trials < 2**19

    # Optional restriction to the L2 order-four domain in RadiusJetGlobal.
    n, old, w = LAYERS[2][0], 2490368, 228
    favorable = sum(comb(old, i) * comb(n - old, w - i) for i in range(225, w + 1))
    assert 2**9 * favorable > comb(n, w)
    assert 358 * 2**10 < 2**19

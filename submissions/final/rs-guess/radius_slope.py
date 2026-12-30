"""Directed rational checks for RadiusSlope.md and RadiusCoverage.md, with no frequency grid."""

from fractions import Fraction as R
from math import comb

from radius_arithmetic import U, log
from radius_pivot import LAYERS, Q, START, lower


def upper(x):
    return -lower(1 / R(x))


def tail(i, y):
    return 1 - (1 - y) ** (i - 1) * (1 + (i - 1) * y)


def exp_upper(x):
    """Sum through degree 19 and bound the remaining ratios geometrically."""
    assert 0 <= x < 21
    term = total = R(1)
    for i in range(1, 20):
        term *= x / i
        total += term
    return total + term * x / 20 / (1 - x / 21)


def clipping_loss(a, root):
    z = R(root, 100000)
    assert 0 < a < 1 and exp_upper(z) * (1 - a) < 1 + z
    return 2 - (1 - a) * (z + 1 + 1 / (1 + z))


def check(layer, t, row):
    n, k, m = layer
    start, cut, end, degree, left, right, coverage = row
    p = R(m, n)
    lo = p * R(199, 200)
    h = k // 2
    a = R(h, m)
    g, rho = R(1, 20), R(1, 2500)
    assert 2 * h == k and 0 < lo < 1 and 1 < start < cut < end < t
    assert tail(start - 1, lo) <= a - g and tail(end, lo) >= a + g
    assert tail(cut - 1, lo) <= a <= tail(cut, lo)
    # Sum of the probabilities of a late hit over the first cut slots.
    early = (cut * lo - 1 + (1 - lo) ** cut - tail(cut, lo)) / lo
    debit = R(end - start, 200) + t * rho / (16 * g)
    b = p * (early + (t - cut) * a - debit)
    s = tail(t, lo)
    triple = tail(t, lo) - comb(t, 2) * lo**2 * (1 - lo) ** (t - 2)
    index = 2 * (1 - lo) / lo * triple
    # Round just these three aggregates outward before combining.
    scale = 10**9
    b = R((b * scale) // 1, scale)
    s = R((s * scale) // 1, scale)
    index = -R((-index * scale) // 1, scale)
    r = p / 2
    empty = 1 - tail(t, p)
    beta = R(log(comb(m, h)), U * (m - h))
    assert beta > 0 and index > 0
    assert 2 * lower(R(Q, h)) + lower(r / (1 - r)) > beta
    maximum = R((t - 1) * h, n)
    assert 0 < b < maximum and s > R(76, 100)

    def score(y, z, j, price):
        f = price(R(Q, k + h))
        P = upper(R(Q, h))
        odds = price(r / (1 - r))
        A = f + 2 * price(p) + (t - 2) * price(1 - r) - beta
        C = 2 * P + odds - beta
        assert A + (t - 2) * lower((1 - p) / (1 - r)) > 0 and C > 0
        # The two upper checks have z = maximum, so the P terms cancel.
        return (
            (1 - y) * price(empty)
            + A * y
            + C * z
            + j * price((1 - p) / (1 - r))
            - 2 * P * maximum
            + beta * (t * p - 1)
        )

    mean = score(s, b, index, lower)
    assert mean > R(385, 1000)
    assert score(R(76, 100), maximum, 0, upper) < 13
    assert score(1, maximum, 0, upper) < 64
    assert rho * p**2 / (lo * (1 - lo)) < (4 * R(14, 1000) * (s - R(76, 100)) ** 2) ** 2
    assert R(385, 1000) - 13 * R(14, 1000) - R(18, 100) > 64 * (
        R(1, 4096) + R(comb(t, 2), 2**77)
    )
    # Coverage alone replaces the pointwise marginal test.
    gap = R(3, 100)
    debit = (clipping_loss(a - gap, left) + clipping_loss(a + gap, right)) / 2
    coverage = R(coverage, 1000)
    assert s >= coverage
    used = n - n // 1000
    assert R(used, n) * tail(t, R(m, used)) > coverage
    assert t * R(7, 8) ** (t - 2) < R(2, 7)
    for corr in (rho, R(1, 5000) if k == 24838 else R(9, 25000)):
        clipped = p * t * (a - corr / (16 * gap)) - debit - 2 * a * p
        assert 0 < clipped < maximum
        bound = score(coverage, clipped, R(39, 100) * t, lower)
        assert bound > R(1, 5)
        bad = R(14, 1000) if corr < rho else R(0)
        assert R(1, m) < corr
        if bad:
            assert bound > R(38, 100)
            assert (
                corr * p**2 * t * (1 - coverage) / 7
                < (bad * (coverage - R(76, 100)) ** 2) ** 2
            )
        assert bound - 13 * bad - R(18, 100) > 64 * (R(1, 4096) + R(comb(t, 2), 2**77))
        print(k, "coverage score above", bound // R(1, 1000), "per mille", corr)
    loss = 2 * upper(R(Q, h)) + upper(r / (1 - r))
    assert 0 < loss < 110
    assert 64 * degree * t + 310 + 110 * R(3, 4000) * n < R(18, 100) * n
    assert 3 * n // 4000 + 1 == (10028 if k == 24838 else 3933)
    assert comb(t, 2) + n * t < Q
    print(
        k, "score per site above", mean // R(1, 1000), "per mille, degree below", degree
    )


if __name__ == "__main__":
    x = R(336, 100)
    assert exp_upper(x) < 1 + x + x**2 / 2 + x**3 / 2
    assert x**2 / (2 + 2 * x + x**2 + x**3) < R(195, 1000)
    rows = (
        (265, 309, 349, 16, 95033, 111368, 905),
        (1329, 1569, 1795, 1, 86476, 102830, 857),
    )
    for args in zip(LAYERS[:2], START[:2], rows, strict=True):
        check(*args)

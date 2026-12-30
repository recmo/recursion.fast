"""Directed rational checks for RadiusPivot.md. Run with assertions enabled."""

from fractions import Fraction as R
from math import comb, factorial

from radius_arithmetic import U, log, up
from radius_harmonic import LAYERS

Q = 1 << 64
# One column per layer in L0, L1, L2 order.
MARKS = (59000, 4900, 430)
GROUP = (200, 300, 450)
START = (1180, 5690, 36500)
COVER = (760, 760, 795)
UNIFORM = (906, 858, 829)
RATE = (118, 12, R(97, 100))
# Realizations sharing the motion, start size, coverage less .001,
# uniform coverage rounded down, motion dimensions per label.
SHARED = (
    (4, 1270, 900, 926, 118),
    (3, 6020, 857, 879, 11),
    (2, 37300, 834, 838, R(3, 5)),
)


def prices(k, t):
    """Coverage proof at occupancy odds four."""
    A = log(180 * Q, 206 * k * t * t)
    B = -log(3, t)
    assert min(A, B) > 0
    return R(A, U), R(B, U), R(log(1, 5), U)


def lower(x):
    return R(log(x.numerator, x.denominator), U)


def component_bounds():
    """Whole-domain scalar bounds in RadiusFiber.md."""
    for (n, k, m), start, rate, goal in zip(
        LAYERS, START, RATE, (160901, 82207, 44418), strict=True
    ):
        credit = R(76 if k == 101 else 77, m - k + 1)
        assert credit < 1 and up(2 * n, m - k) < 3 * 2**14
        gain = lower(R(start, 3)) - credit
        assert 0 < gain < 64
        assert (64 - gain) * (goal - 1) < 64 * rate * start
        print("full scalar sample", m, "dimension at least", goal)


def extensions():
    """Uniform over all masks, including every extension of a coverage sample."""
    rows = (
        (1279, 928, 100, 830000, 320000),
        (6078, 882, 400, 250000, 96000),
        (37367, 838, 500, 27000, 10000),
    )
    for (n, k, m), (start, c, extra, base, extended) in zip(LAYERS, rows, strict=True):
        w = m - k
        last = up(2 * n, w)
        assert 4 <= start < last and last + extra < 2**16
        assert (start - 1) * w + k - n >= R(c * n, 1000)
        assert 10000 * comb(start, 2) < 2**44
        assert (
            10000 * (n - m) ** (start - 1) * (n + (start - 1) * m)
            < (9999 - 10 * c) * n**start
        )
        A, _, _ = prices(k, last + extra)
        assert 2 * A + lower(R(last + extra, 3)) > 64
        for q, goal in [(0, base), (extra, extended)]:
            for t in (start, last):
                s = R(c * n, 1000) if t == start else (t - 1) * w + k - n
                u = t + q
                A, B, empty = prices(k, u)
                # B upper for the cost and lower for the dimension discount.
                score = A * s - B * (u - 1) * k + n * empty - 320
                assert score > (64 - lower(R(u, 3))) * goal
        print("extensions", m, extra, "dimensions", base, extended)


def deletion(n, k, m, first, rate):
    # All bounds and hence all priors are fixed before the draws.
    bound = min(n, (first * (m - k) + k) // 2)
    t = first
    union = pairs = bound
    trials = 0
    while t > 3:
        trials += 1
        K = (t - 1) * k
        assert union + pairs <= t * m - K
        q = min(R(4, 5), R(pairs, n))
        r = min(R(1, 2), (1 + R(K, pairs)) / t)
        A = lower(Q * q * (1 + t * r) / (k * (1 - q) * t * t)) + (t - 2) * lower(1 - r)
        B = -lower(r / (1 - r))
        assert A > 0 and B >= 0
        cap = (330 + 64 * rate * t + B * K - n * lower(1 - q)) // A
        pairs = min(pairs, cap)
        if pairs * (t - 2) < K:
            print("deletion", m, first, bound, t, trials)
            return trials
        smaller = 16 * t // 17
        union = (smaller * union + (t - smaller) * pairs) // t
        t = smaller
    raise AssertionError("insufficient deletion bound")


def spread(n, k, m, start, cover, uniform, lanes, rate):
    top = up(2 * n, m - k)
    bits = 76 if k == 101 else 77
    credit = R(bits, m - k + 1)
    assert 1000 <= start < top
    # Illustrative coverage at constant frequencies m/n.
    assert (
        1000 * (n - m) ** (start - 1) * (n + (start - 1) * m)
        < (1000 - uniform) * n**start
    )
    # Lower bound on the number of ordered distinct prefixes.
    assert 10**6 * comb(top, 2) < 1 << bits
    w = m - k
    c = R(cover * n, 1000 * start)
    assert c * start <= (start - 1) * w + k - n and 0 < c < w
    assert start * m < 8 * n  # coverage probability
    # Example with half the sites and up to 1% outside for scalar rows.
    region = n // 2
    tail = m // 100 if lanes == 1 else 0
    assert w - c - tail > 0
    a = -((k - w - region) // (w - c - tail))
    hits = m - tail
    assert 4 <= a <= start and (w - c - tail) * a >= region + w - k
    miss = (region - hits) ** (a - 1) * (region + (a - 1) * hits)
    assert region * (1 - R(miss, region**a)) >= (c + R(n, 1000 * start)) * a
    # Early sizes. Use odds 4t/start and weight parameter 3/t.
    A, B, empty = prices(lanes * k, start)
    base = A * c - B * k + empty * n / start + credit * (2 * c + 1) - 64 * rate
    slope = c + k - R(n, start)
    assert slope > 0
    early = min(start * base, 4 * (base + slope * R(log(start, 4), U))) - credit * k
    # Late sizes. At start the early bound already suffices.
    A, B, empty = prices(lanes * k, top)
    K = (top - 1) * k
    sites = (top - 1) * w + k - n
    late = (
        A * sites
        - B * K
        + n * empty
        + credit * (2 * sites + K - top * (k - 1))
        - 64 * top * rate
    )
    print("spread", m, lanes, "example", a, "score floors", int(early), int(late))
    assert min(early, late) > 360
    return top - 3


if __name__ == "__main__":
    # Positive series with the remaining tail bounded geometrically.
    exp3 = sum(R(3**i, factorial(i)) for i in range(13))
    assert 2 * (exp3 + 2 * R(3**13, factorial(13))) + 1 < R(206, 5)
    component_bounds()
    extensions()
    total = 0
    for (n, k, m), marks, group, start, cover, uniform, rate in zip(
        LAYERS, MARKS, GROUP, START, COVER, UNIFORM, RATE, strict=True
    ):
        top = up(2 * n, m - k)
        assert marks >= m and top * (marks - k) + k >= 2 * n
        total += deletion(n, k, marks, top, rate)
        total += deletion(n, k, m, group, rate)
        total += spread(n, k, m, start, cover, uniform, 1, rate)
    for (n, k, m), (lanes, start, cover, uniform, rate) in zip(
        LAYERS, SHARED, strict=True
    ):
        total += spread(n, k, m, start, cover, uniform, lanes, rate)
    assert total < 2**17 and 8192 * total < 2**30
    print("trials", total)

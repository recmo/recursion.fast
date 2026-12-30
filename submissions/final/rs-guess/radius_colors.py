"""Directed rational checks for RadiusColors.md. No search over site profiles."""

from fractions import Fraction as R
from functools import cache
from itertools import pairwise
from math import comb

from radius_arithmetic import up
from radius_pivot import LAYERS, Q, lower
from radius_slope import upper

S = 2**96


@cache
def power(y, i):
    """Enclose (1-y)^i by repeated squaring."""
    assert 0 < y < 1 and i >= 0
    a = b = S
    u, v = y.denominator - y.numerator, y.denominator
    for bit in bin(i)[2:]:
        a, b = a * a // S, up(b * b, S)
        if bit == "1":
            a, b = a * u // v, up(b * u, v)
    return R(a, S), R(b, S)


def prices(k, m, p, t):
    r = p * R(27, 100)
    w = k // 3
    assert 0 < r < p < 1
    F = lower(R(Q, k + w))
    P = upper(R(Q, w))
    h = k // 2
    beta = lower(comb(m, h)) / (m - h)
    share = R(1, 10)
    O = lower(r * share / (1 - r))
    U = lower(r * (1 - share) / (2 * (1 - r)))
    bonus = U - 2 * O - beta
    assert bonus > 0
    e = (t - 1) * lower(1 - p) + lower(1 + (t - 1) * p)
    pair = F + 2 * lower(p) + (t - 2) * lower(1 - r)
    slope = lower((1 - p) / (1 - r))
    assert slope < 0 and pair + (t - 2) * slope > e
    assert F / 2 + O > 0 and P > F > 0 and O < 0
    return F, P, O, U, beta, bonus, e, pair, slope


def slot_sums(y):
    """Two-hit probability bounds and a clipped sum over consecutive slots."""
    odds = y / (1 - y)

    @cache
    def tail(i):
        lo, hi = power(y, i)
        return 1 - hi * (1 + i * odds), 1 - lo * (1 + i * odds)

    def segment(start, end, a, b, cap):
        """Sum min(cap, a Pr[>=2] + b Pr[=1]) over predecessor counts."""
        assert a >= b >= 0 and 0 < cap

        def value(i, side):
            return a - (a + (a - b) * i * odds) * power(y, i)[1 - side]

        l, h = start, end
        while l < h:
            mid = (l + h) // 2
            if value(mid, 0) >= cap:
                h = mid
            else:
                l = mid + 1
        # For i < l any overshoot is bounded by the endpoint enclosure.
        loss = max(0, value(l - 1, 1) - cap) if l > start else 0

        def partial(i, side):
            return (
                i * a - (a * (1 - power(y, i)[side]) + (a - b) * tail(i)[1 - side]) / y
            )

        return partial(l, 0) - partial(start, 1) + (end - l) * cap - (l - start) * loss

    return tail, segment


def verify(layer, bits, gap, maximum, degree_fee):
    gap = R(gap, 100)
    n, k, m = layer
    p = R(m, n)
    t = round(R(31, 10) / p)
    j = round(R(11, 10) / p)
    y = p * R(199, 200)
    assert 1 < j < t and 0 < y < p
    F, P, O, _U, beta, bonus, e, pair, slope = prices(k, m, p, t)
    tail, segment = slot_sums(y)
    odds = y / (1 - y)
    s, hi = tail(t)
    triple = hi - comb(t, 2) * y * y * power(y, t - 2)[0]
    index = 2 * triple / odds
    flag = tail(j)[1] + j * (p - y)
    base = (1 - s) * e + s * pair + slope * index - flag - P * k * (t - 1) / n
    base += (bits if k == 101 else 0) * (R(t, n) - (1 - s) / (m - k + 1))
    base -= (P - F / 2) * j / n

    def clip(a, b, cap, g):
        assert g < cap

        def at(level):
            return segment(0, j, a, b, level) + segment(j, t, a, 0, level)

        return p * (at(cap - g) + at(cap + g)) / 2

    def credit(c):
        v = c * (2 - c)
        a = clip(1 + v, 0, R(k, m), gap)
        b = clip(1 + v, 2 * c, R(k, m), gap)
        f = clip(v, 0, R(k // 2, m), gap / 2)
        return (
            base
            + (F / 2 + O) * a
            + (P - F / 2) * b
            + bonus * f
            + beta * v * p * (t - (1 - power(y, t)[0] + hi) / y)
        )

    pieces = 10
    scores = [credit(R(i, pieces)) for i in range(pieces + 1)]
    assert all(x <= z for x, z in pairwise(scores))

    # Degree-two Bernstein coefficients after interpolating both colors.
    def cross(i, j):
        return (i * scores[j] + (pieces - i) * scores[pieces - j]) / pieces

    binary = min(
        min(cross(i, i), (cross(i, i + 1) + cross(i + 1, i)) / 2)
        for i in range(pieces // 2 + 1)
    )
    # Fraction of mark mass missing below y. An earlier second hit
    # can cost one extra flag. Later indicator values have range 2,2,1.
    variation = p * (
        t * (pair - e + R(bits if k == 101 else 0, m - k + 1)) + j
    ) + p * y * comb(t, 2) * (2 * (P + O) + bonus + beta)
    # Removing the mass outside the two largest colors, then renormalizing,
    # costs at most twice that mass times the gap to the zero-color bound.
    penalty = 2 * (binary - scores[0])
    corr = p * t * (4 * (P + O) + 2 * bonus) / (16 * gap)
    assert binary > R(189, 100) and variation < 600 and penalty < 48 and corr < maximum
    # Cover every allowed dimension of a polynomial subtracted from the slope.
    if degree_fee:
        assert P * (t - 1) / n <= degree_fee
    assert (degree_fee == 0) == (k == 101)
    assert 0 < beta < 2 and t * m < 4 * n and t * bits < 2 * n and P < 64
    assert 256 * (R(comb(t, 2), 2**bits) + R(1, 2**20)) < R(1, 2000)
    assert R(n, 2000) - 20 > 310
    print(
        k,
        t,
        j,
        "base",
        float(binary),
        "costs",
        float(variation),
        float(penalty),
        float(corr),
    )


if __name__ == "__main__":
    rows = ((77, 10, 370, R(4, 1000)), (77, 10, 370, R(55, 1000)), (76, 13, 300, 0))
    for layer, row in zip(LAYERS, rows, strict=True):
        verify(layer, *row)

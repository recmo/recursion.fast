"""Integer checks for the random restriction lemma in RadiusTransfer.md."""

from fractions import Fraction as R
from math import comb

S = 2**128
UNIT = 2**17


def tail(n, a, m, w, count=128):
    """Bracket the hypergeometric upper tail by a partial sum and geometric tail."""
    assert 0 < w < w + count < m <= min(a, n - a)
    # Only the starting probability requires large binomial coefficients.
    mass, rem = divmod(S * comb(a, w) * comb(n - a, m - w), comb(n, m))
    lower, upper = mass, mass + int(rem != 0)
    lo, hi = lower, upper
    for i in range(w, w + count):
        u = (a - i) * (m - i)
        v = (i + 1) * (n - a - m + i + 1)
        assert 0 < u < v
        lo = lo * u // v
        hi = -(-hi * u // v)
        lower += lo
        upper += hi
    return R(lower, S), R(upper, S) + R(hi * u, S * (v - u))


def price(p, pair, bits, old_bits, maximum):
    threshold = R(1, 2 ** (bits - old_bits))
    assert p > threshold
    # E[X^2] <= pair + 1/N, where X is the retained fraction.
    assert pair + R(1, 2**bits) < maximum * (p - threshold) ** 2
    print(bits, "bits, probability multiplier below", maximum)
    return maximum


def tangent(n, a, m, w, h, x, r, terms, exponent):
    """Bracket survival and majorize its pair probability by one tangent."""
    assert m - h < w < m and 2 * m < n and h < a < n - h and m - h < n - a - h
    assert 0 < x < h and r > 1
    p, upper = tail(n, a, m, w, terms)
    assert R(1, 2**exponent) < p <= upper < R(2, 2**exponent)

    def f(i):
        return tail(n - h, a - i, m - h, w - i, terms)

    lo, hi = f(x)
    assert f(x + 1)[1] <= r * lo and r * f(x - 1)[1] <= lo
    pair = hi**2 * (1 + R(a, n) * (r**2 - 1)) ** h / r ** (2 * x)
    return p, pair


def first():
    p, pair = tangent(102 * UNIT, 96 * UNIT, 66160, 62500, 24837, 23510, R(421, 400), 128, 15)
    return price(p, pair, 95, 77, 190)


def middle():
    p, pair = tangent(41 * UNIT, 40 * UNIT, 5535, 5450, 1555, 1536, R(1503, 1000), 30, 19)
    return price(p, pair, 122, 101, 265)


def all_marks(m, h, bits, old_bits, maximum):
    n, a = 20 * UNIT, 19 * UNIT
    assert 0 < h < m and 2 * m <= a
    p = R(comb(a, m), comb(n, m))
    pair = R(comb(a, 2 * m - h), comb(n, 2 * m - h))
    return price(p, pair, bits, old_bits, maximum)


if __name__ == "__main__":
    assert 2100 * middle() < 2**20
    total = 9243 * first() + 2381 + 923 * all_marks(510, 100, 116, 76, 270)
    assert total < 2**21
    print(total, "units of 2^-280")
    assert 358 * all_marks(225, 25, 90, 72, 16) < 2**13

    # L2 without the extra initial sample. A first moment suffices.
    n, a = 20 * UNIT, 19 * UNIT
    p = R(sum(comb(a, i) * comb(n - a, 527 - i) for i in range(510, 528)), comb(n, 527))
    assert p > R(1, 32) + R(1, 885)
    assert total + 923 * 885 + 358 * 16 < 2**22

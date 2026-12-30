"""Directed rational checks for RadiusRelations.md."""

from fractions import Fraction as R
from math import comb, factorial

from radius_arithmetic import U, log, up
from radius_harmonic import LAYERS, Q, upper_log
from radius_span import check_corrections

# t0, coverage (per thousand), triple lower and upper bounds (percent),
# short correction degree bound, erasures, rational coefficient lengths.
ROWS = (
    (1180, 761, 22, 16, 256, 17, (400, 90)),
    (5690, 761, 37, 15, 16, 362, (25,)),
    (36500, 796, 47, 28, 2, 2165, (2,)),
)


def check(layer, row):
    n, k, m = layer
    start, coverage, triples, limit, short, erased, lengths = row
    check_corrections(layer, start, coverage, short, triples, limit)
    assert 100 * erased * m < (triples - limit) * n
    assert short <= lengths[0]
    t = up(2 * n, m - k)
    cap = 1 << (76 if k == 101 else 77)
    B = up(12 * n, m - k)
    bad = R(comb(t, 2), cap)
    trials = 0
    for r, length in enumerate(lengths, 1):
        assert r == 1 or length <= lengths[r - 2]
        b = r + 1
        v = b * length
        w = m - k + 1 - 2 * (length - 1)
        d = up(b * n, w)
        T = up(10 * r * n, w)
        assert b < d < T <= B**r
        G = R(log(factorial(b) * Q, 2 * v * d**b), U)
        P = upper_log(b * Q, v)
        assert G > 0
        norm = (R(1, r) + b + R(1, b + 1)) * R(1000 * n, 693 * (d - 1))
        harm = R(694, 1000) * upper_log(T, r) + R(1, r)
        gain = G * ((w - R(m - k, 12)) / r - R(n, T))
        cost = R(340, r) + harm * (P * (v - 1) + upper_log(length)) + norm
        assert gain > cost
        print(k, r, "bound", B**r, "margin", int(gain - cost))
        trials += T - r
        bad += comb(t, r + 2) * R(B**r, cap)
    assert bad < R(1, 10000)
    assert R(1, 1000) - bad - R(1, 10000) > R(1, 4096)
    return trials


# Dimension in each row, noncollinear percentage, matching size, erasures.
SPARSE = ((150, 15, 6, 5), (9, 15, 10, 335), (1, 25, 15, 2465))


def high_degree(layer, row, params):
    n, k, m = layer
    a, limit, h, erased = params
    t = up(2 * n, m - k)
    cap = 1 << (76 if k == 101 else 77)
    B = up(12 * n, m - k)
    w = m - k + 1
    d = up(2 * n, w)
    T = up(10 * n, w)
    assert 2 < d < T <= B
    # Charge 192 bits for the choice of library in both root tests.
    G = R(log(Q, 2 * k * d**2), U)
    P = upper_log(Q, k)
    norm = R(10000 * n, 3 * 693 * (d - 1))
    harm = 1 + R(694, 1000) * upper_log(T)
    gain = G * (w - R(m - k, 12) - R(n, T))
    slot = (3 * a - 1) * P + upper_log(3 * a) + 3 * a * upper_log(k)
    cost = 340 + 192 + harm * slot + norm
    assert G > 0 and gain > cost

    bad = Q**3 * R(comb(t, 3) * B, cap)**h
    assert bad < R(1, 10000)
    assert R(1, 1000) - 3 * R(1, 10000) > R(1, 4096)
    price = R(log(Q, 4 * k * comb(t, 3)), U)
    charge = n + 340 + 192 + t * (2 * a * P + a * upper_log(k))
    assert price * limit * n > 100 * charge
    assert 100 * m * (erased + 3 * (h - 1)) < (row[2] - limit) * n
    print(k, "high degree margin", int(gain - cost), "erasures", erased)
    return T  # T-1 list trials and one two-column trial


# log2 C, log2 T, root ordering parameter W.
WHOLE = ((12, 12, 12000), (16, 14, 750), (18, 17, 48))


def whole_list(layer, sparse, params):
    n, k, m = layer
    a = sparse[0]
    y, x, W = params
    C, T = 1 << y, 1 << x
    B = up(12 * n, m - k)
    assert 16 <= T <= n * B < 2**40
    lo, hi = R(693, 1000), R(694, 1000)
    b = R(log(6 * Q, (2 * k + W) * C), U)
    g = b - 2 * x
    assert g > 4 / lo
    P = upper_log(2 * Q, W)
    J = a * (2 * P + upper_log(k)) + n / (C * lo)
    V = 532 + 2 * upper_log(T * a) - 4 * R(log(2 * Q, W), U)
    assert 532 > 4 * P
    # Tangent to 1/G at t = 16, intercept plus slope times t.
    value = 1 / (b - 8)
    intercept = value - 2 * value**2 / hi
    slope = 2 * value**2 / (16 * lo)
    assert 1 > 2 * value / lo
    U0 = intercept / 2 + slope * x * hi
    ratio = (b - 2) / g
    integral = hi**2 * upper_log(ratio.numerator, ratio.denominator) / 2
    cost = J * integral + (V + J) * U0
    margin = R(m - 1, 2) - R(n, T) - cost
    print(k, "whole list cap", n * B, "margin (thousandths)", int(1000 * margin))
    assert margin > 1
    return T - 2


if __name__ == "__main__":
    assert sum(R(10**i, factorial(i)) for i in range(11)) > 10000
    total = sum(check(*pair) for pair in zip(LAYERS, ROWS, strict=True))
    assert total < 2**19
    print(total, "projective trials")
    extra = sum(high_degree(*args) for args in zip(LAYERS, ROWS, SPARSE, strict=True))
    assert extra < 2**18
    print(extra, "high degree trials")
    whole = sum(whole_list(*args) for args in zip(LAYERS, SPARSE, WHOLE, strict=True))
    assert whole < 2**18
    print(whole, "whole list trials")

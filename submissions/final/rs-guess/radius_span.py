"""Directed rational checks for RadiusSpan.md."""

from fractions import Fraction as R
from math import factorial
from radius_arithmetic import U, log, up
from radius_harmonic import LAYERS, Q, upper_log

ROWS = (((1100, 16), (350, 64), (100, 256)), ((65, 16), (19, 128)), ((3, 16),))


def check(layer, r, width, power, split):
    n, k, m = layer
    b = r + 1
    w = m if split else m - k + 1
    v = r * up(k, power) if split else width
    d = up(b * n, w)
    T = up(10 * r * n, w)
    G = R(log(factorial(b) * Q, 2 * v * d**b), U)
    P = upper_log(r * Q, v)
    assert G > 0 and b < d < T and r <= v < Q
    norm = (R(1, r) + b + R(1, b + 1)) * R(1000 * n, 693 * (d - 1))
    harm = R(694, 1000) * upper_log(T, r)
    scores = []
    # The score lower bound is affine in the number of common sites.
    for a in (0, k - 1):
        dim = R(r * (k - a + power - 1), power) if split else width
        gain = G * ((m - a - R(m - k, 50)) / r - R(n, T))
        scores.append(gain - R(340, r) - harm * P * dim - norm)
    assert min(scores) > 0
    # Each coordinate degree bound can take at most v values.
    return (T - r) * v**r, T, min(scores)


def check_corrections(layer, start, coverage, d, triples, limit):
    n, k, m = layer
    end = up(2 * n, m - k)
    gap = R(coverage - 280 - 10 * triples, 1000)
    assert gap > 0 and 2 * (gap * n) ** 2 > 10 * start * m**2
    assert start * (start - 1) * 10000 < 2 * 2**76
    # (1-2/t)^(t-2) <= exp(-2+4/t), using eight Taylor terms below.
    x = 2 - R(4, start)
    assert 2 < R(28, 100) * sum(x**i / factorial(i) for i in range(8))
    groups = end * (end - 1) * (end - 2) // 6
    gain = R(log(Q, 4 * d * groups), U)
    cost = n + 340 + 2 * d * (end - 1) * upper_log(Q, d)
    assert gain * n * limit > 100 * cost
    print(k, "short corrections", d, "collinear percent above", triples - limit)


if __name__ == "__main__":
    partial = sum(R(2, (2 * i + 1) * 3 ** (2 * i + 1)) for i in range(3))
    assert R(693, 1000) < partial and partial + R(2 * 9, 8 * 7 * 3**7) < R(694, 1000)
    total = 0
    for layer, rows in zip(LAYERS, ROWS, strict=True):
        n, k, m = layer
        factor = up(50 * n, m - k)
        bound = 1
        for r, (width, power) in enumerate(rows, 1):
            if r > 1:
                assert width <= rows[r - 2][0] and power % rows[r - 2][1] == 0
            assert power & (power - 1) == 0
            bound *= factor
            margins = []
            for split in (False, True):
                trials, T, margin = check(layer, r, width, power, split)
                assert T <= bound
                total += trials
                margins.append(int(margin))
            print(k, r, width, power, bound, margins)
        assert bound < 1 << (76 if k == 101 else 77)
    assert total < 2**38
    print("trials", total)

    assert sum(R(10**i, factorial(i)) for i in range(11)) > 10000
    check_corrections(LAYERS[0], 1180, 761, 256, 22, 16)
    check_corrections(LAYERS[1], 5690, 761, 16, 37, 15)
    check_corrections(LAYERS[2], 36500, 796, 2, 47, 28)
    n, k, _ = LAYERS[0]
    a = R(442692, 10**6) + 29 * R(879, 10**7)
    assert a * R(77, 100) * n < n * R(log(5), U) / 64 + R(133845, 10**6) * 1237 * k

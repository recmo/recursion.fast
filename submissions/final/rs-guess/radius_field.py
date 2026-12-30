"""Directed rational checks for RadiusField.md."""

from fractions import Fraction as R
from math import comb, factorial

from radius_arithmetic import U, log, up
from radius_harmonic import LAYERS, Q, upper_log
from radius_order import ROWS, ranks


def lg(x):
    return upper_log(x.numerator, x.denominator)


def check(layer, thresholds):
    n, k, m = layer
    B = up(50 * n, m - k)
    qmax = {24838: 2759, 1556: 194, 101: 0}[k]
    trials = 0
    low, high = R(693, 1000), R(694, 1000)
    for r, qmin in enumerate(thresholds, 1):
        assert qmin <= qmax
        C = up(12 * n, m)
        T = up(20 * r * n, m)
        W = k // 2
        assert T <= B**r < 2**77
        b = R(log(factorial(r + 1) * Q, (r * k + W) * C), U)
        F = b - r * upper_log(T)
        G = b - r * R(log(r), U)
        P = upper_log(2 * r * Q, W)
        shared = P + upper_log(k - 1, qmin)
        assert F > 2 * r / low
        integral = high**2 * lg(G / F) / r
        mean = r * (1 + high * upper_log(T, r))
        assert r <= mean <= T
        price = b - r * lg(mean)
        assert price > 0
        norm = n / (C * low)
        margins = []
        for q in (qmin, qmax):
            for D in (0, R(k - 1, q)):
                gain = (m - k + 1 + q * D - R(n, B)) / r - R(n, T)
                cost = integral * (P * r * (D + 1) + norm)
                cost += (340 + 2 * (q + 1) * shared + norm) / (r * price)
                margins.append(int(1000 * (gain - cost)))
                assert gain > cost
        print(k, r, "minimum margin in thousandths", min(margins))
        trials += (T - r) * (qmax - qmin + 1) * ((k - 1) // qmin + 1)
    return trials


def sample(layer, row, thresholds, size):
    n, k, m = layer
    top, _, _ = row
    if thresholds:
        q = thresholds[0]
        qmax = {24838: 2759, 1556: 194, 101: 0}[k]
        rank = 1 + (k - 1) // (qmax + 1)
        assert 2 * rank <= top
    else:
        q = 17
        rank = 1 + (k - 1) // q
    assert rank <= top
    # Reuse the affine bounds of RadiusOrder section 2.
    M = list(ranks(layer, rank))[-1][1]
    assert M >= up(50 * n, m - k)
    t = up(2 * n, m - k)
    jumps = ((k - 1) // q).bit_length()
    assert q * (1 << jumps) > k - 1 and jumps < size - 2
    bad = comb(t, size) * 2 ** (size - 2) * R(M, 2**76) ** (size - 2 - jumps)
    assert bad < R(1, 10000)
    print(k, "index", q, "rank", rank, "bound", M, "jumps", jumps, "sample", size)


if __name__ == "__main__":
    total = 0
    for layer, row, thresholds, size in zip(
        LAYERS, ROWS, ((9, 56), (11, 90), ()), (18, 14, 9), strict=True
    ):
        total += check(layer, thresholds)
        sample(layer, row, thresholds, size)
    assert total < 2**36
    print("trials", total)

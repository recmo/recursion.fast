"""Directed rational checks for RadiusOverlap.md."""

from fractions import Fraction as R
from math import comb

from radius_arithmetic import U, log, up
from radius_harmonic import LAYERS, Q, upper_log


def five(layer, delta, V, N):
    n, k, m = layer
    F = R(log(Q, k), U)
    A = upper_log(5 * n, V)
    assert A + upper_log(Q, k) / 3 < 64 and 512 * m * 10 < N
    # Lower bound the quadratic on the whole real line.
    constant = 6 * F - 10 * A
    linear = 10 * A - 7 * F
    leading = 4 * F - 5 * A
    assert leading > 0
    gain = (constant - linear**2 / (4 * leading)) * V
    cost = 311 + upper_log(k) + R(5000 * V, 693) + 256 * delta
    assert gain > cost
    print(k, "five-label margin", int(gain - cost))


def harmonic(layer, delta, V, N):
    n, k, m = layer
    w = m - k
    L = 6
    W = k // 4
    d = up(2 * n, w)
    T = 10 * d
    assert L < T < N and comb(L + 1, 2) * m < N
    assert 2 * V * N**2 < (2 * V + 1) * (N - 1) * (N - 2)
    a = 2 * V + 1
    assert 2 * a < m
    G = R(log(Q, (k + W) * d * d), U)
    P = upper_log(Q, W)
    C = 310 + m * (1 + upper_log(272 * n, 100 * m))
    J = P * (delta + 1) + a * upper_log(m, a) + (m - a) * upper_log(m, m - a)
    harm = R(694, 1000) * upper_log(2 * T - 1, 2 * L - 1)
    assert V < w and G > 0
    union = w * sum((1 - R(V, w)) ** i for i in range(L)) / L - 1
    margin = G * (union - R(n, T)) - C / L - J * harm - R(3000 * n, 693 * d)
    assert margin > 0
    print(k, "harmonic margin", int(margin))
    return T - L


def short_lists():
    """Unconditional bounds with 129 more agreements than the dimension."""
    n, k, m = LAYERS[2]
    assert (n, k, m) == (2621440, 101, 230)
    T = 1 << 17
    trials = 0
    bits = 17
    for j, start, debit in (
        (5, 3, 0),
        (6, 4, 8),
        (7, 7, 10),
        (8, 8, 11),
        (9, 10, 12),
        (10, 11, 13),
    ):
        L = 1 << start
        w = m - k + j
        bits += debit
        assert (j + 1) * n * 2**42 <= 8 * Q
        upper = R(n, T) + sum(
            (R(317, 2 ** (i + 1)) + R(63 * j * 694, 1000) + R(4000, 693)) / (42 - i)
            for i in range(start, 17)
        )
        overlap = R(j - 1) if j == 5 else R(w, 2**debit)
        lower = w - (L - 1) * overlap / 2
        assert lower - upper > R(6, 100)
        print(j, w, bits, "union margin in thousandths", int(1000 * (lower - upper)))
        trials += T - L
    assert bits == 71
    return trials


def shared_roots():
    """The general split and its optional extension through dimension 13."""
    n, _, m = LAYERS[2]
    block = 1 << 17
    slope = R(33, 4)
    for bits, tenth in (
        (32, 988),
        (53, 963),
        (67, 946),
        (76, 935),
        (116, 915),
        (116, 887),
        (136, 862),
        (156, 838),
    ):
        assert bits + slope * (R(tenth, 10) - 100) >= 22
    assert 22 - slope * 130 / 2**10 > 20
    assert 22 - slope * 130 / 2**20 > R(87, 4) and R(8, 5) ** 4 < 8
    assert 2**21 > 100 * 2**10
    assert min(slope * R(99, 100) - upper_log(100), slope / 2 - 1) > R(1000, 693)
    assert 90 + R(m - 90, 100) < R(915, 10)
    assert 82 + R(m - 82, 100) < R(835, 10)
    assert (1 - R(96, 100)) * 2**21 * R(8, 5) > 2**17

    def retained(h):
        return 22 + slope * (100 - h - R(m - h, 100)) - 5

    for h, bits in ((95, 35), (93, 58), (91, 71), (90, 73)):
        assert retained(h) > bits
    assert retained(83) > 73 + R(57, 4) * 5
    assert (143**4 << 57) >= n**4

    kept = sum(comb(n - block, i) * comb(block, 142 - i) for i in range(132, 143))
    assert 8 * kept > 7 * comb(n, 142)
    assert 8 * 214 < 2**11
    for bits, widths in (
        (76, (108, 105, 101, 98, 94, 91)),
        (116, (124, 120, 115, 109, 104, 99)),
        (136, (134, 129, 123, 117, 112, 106)),
        (156, (146, 140, 134, 127, 120, 114)),
    ):
        for h, cap, width in zip(
            range(96, 90, -1), (17, 25, 35, 46, 58, 71), widths, strict=True
        ):
            assert 2 * (width - h + 1) * comb(width, h) * 2**cap <= 2**bits
    print("L2 overlap and region bounds passed")


if __name__ == "__main__":
    partial = sum(R(2, (2 * i + 1) * 3 ** (2 * i + 1)) for i in range(3))
    assert R(693, 1000) < partial and partial + R(18, 8 * 7 * 3**7) < R(694, 1000)
    total = 2
    for layer, delta, V in zip(LAYERS[:2], (400, 23), (1740, 115), strict=True):
        five(layer, delta, V, 2**32)
        total += harmonic(layer, delta, V, 2**32)
    small = short_lists()
    assert 128 * total + small < 2**24
    print(total, "trials at 310 bits,", small, "at 317 bits")
    shared_roots()

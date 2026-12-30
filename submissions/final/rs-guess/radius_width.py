"""Directed rational checks for RadiusWidth.md, independent of prefix width."""

from fractions import Fraction as R
from math import comb, factorial

from radius_arithmetic import U, log, up
from radius_harmonic import LAYERS, Q, upper_log

# j0, field power, u, cap exponent, C, T, g, log-width tangent point.
ROWS = (
    (2800, 4, R(7), 77, 2400, 5300, R(5, 4), 5),
    (180, 4, R(27, 5), 77, 20000, 29500, R(5, 4), 7),
    (11, 8, R(4), 76, 90000, 190000, R(5, 4), 8),
)
LOW, HIGH = R(693, 1000), R(694, 1000)
SHIFT = R(11, 5)


def lg(x):
    return upper_log(x.numerator, x.denominator)


def verify(
    n, k, m, j0, power, u, bits, C, T, g, z0, *, rational=False, short_only=False
):
    loss = 110 if rational else 0
    w0 = m - k + j0 - loss
    Y = upper_log(n, w0)
    assert upper_log(T) + u * Y < bits
    assert 5000 <= T < 2**18 and up(k, power) < 8192
    assert u >= 2 and 1 <= g <= R(13, 10) and 2 * (g * n / w0 + 1) <= T
    r = u / (u - 1)
    assert 2 * HIGH * g / r <= R(3, 2)
    assert SHIFT * (1 - SHIFT / 25) > 2
    assert R(11, 100) * (1 - SHIFT / 25) >= R(1, 10)
    assert R(11, 100) * R(3, 2) + R(11, 2 * T) < R(1, 5)
    hit = 1 - 1 / sum(g**i / factorial(i) for i in range(9))
    assert not (short_only and rational)
    ranges = [] if short_only else [(j0 // power + 1, up(k, power))]
    if not rational:
        ranges.insert(0, (j0, j0))
    for lo, hi in ranges:
        W = max(2, hi // 4)
        root, weight, shared = hi, Q, 0
        if rational:
            W = k // 4
            root, weight = k, 2 * Q
            shared = 22 * upper_log(8 * Q * k**2, W)
        P = upper_log(weight, W)
        p0 = R(log(weight, W), U)
        G = R(log(2 * Q, (root + W) * C), U)
        F = G - upper_log(T)
        a = G - lg(g)
        a_upper = G + lg(1 / g)
        assert F > 25 and a - Y > 25 and a_upper - Y >= F
        assert 0 < z0 < Y
        for j in sorted({lo, hi}):
            w = w0 if lo == hi else m - k + power * j - power + 1 - loss
            assert r * j < w
            A = j * lg(R(272, 100) * r) + n / (C * LOW)
            extra = max(0, 330 + shared + upper_log(n) + A + j * Y - R(4, 5) * p0 * j)
            M = j * (R(9, 10) * P + lg(R(272 * n, 100 * hi) / r)) + (hi - j) / LOW
            assert M > j * (a - SHIFT)

            # Expand the chord and tangent directly as c + linear*z - quad*z².
            left = M / (a - SHIFT)
            right = (M - j * Y) / (a - SHIFT - Y)
            slope = 1 / (a_upper - z0)
            intercept = HIGH * lg((a_upper - z0) / F) + z0 * slope
            c = (r * left + extra / (F - SHIFT)) / g + HIGH * A * intercept
            linear = r * (right - left) / (g * Y) + HIGH * (j * intercept - A * slope)
            quad = HIGH * j * slope
            assert quad > 0
            margin = (
                (w - r * j) * hit / g - R(n, T) - c - max(0, linear) ** 2 / (4 * quad)
            )
            print(k, j, "margin in thousandths", int(1000 * margin))
            assert margin > 0


if __name__ == "__main__":
    # exp(-3/2) > .22 by bounding the tail geometrically.
    x = R(3, 2)
    assert sum(x**i / factorial(i) for i in range(9)) + 2 * x**9 / factorial(9) < R(
        50, 11
    )
    for layer, params in zip(LAYERS, ROWS, strict=True):
        verify(*layer, *params)

    # Simultaneous over rational maps of degrees up to ten.
    trials = 0
    for (n, k, m), (q, u, bits, C, T, z0, size) in zip(
        LAYERS[:2],
        [(4, R(29, 5), 67, 2400, 5300, 5, 54), (5, R(7, 2), 57, 18000, 29500, 7, 24)],
        strict=True,
    ):
        trials += 1 + (11 - q) * up(k, q) * (T - 1)
        collision = comb(n, 110) * n**110 * R(22, Q) ** 110 * R(2 * Q, 11) ** 22
        assert collision < R(1, 2**330)
        verify(n, k, m, 1, q, u, bits, C, T, R(5, 4), z0, rational=True)
        # Simultaneous with the index and rank sampling events.
        t = up(2 * n, m - k)
        jumps = ((k - 1) // q).bit_length()
        assert jumps < size - 2
        assert comb(t, size) * 2 ** (size - 2) * 10000 < 2 ** (
            (77 - bits) * (size - 2 - jumps)
        )
        print(k, "subset", size, "strict increases", jumps)
    assert R(1, 1000) - 5 * R(1, 10000) > R(1, 4096)
    assert trials < 2**29
    print("rational trials at most", trials)

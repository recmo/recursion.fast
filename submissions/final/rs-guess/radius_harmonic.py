"""Integer and rational checks for RadiusHarmonic.md. No frequency grid."""

from fractions import Fraction as R
from math import comb

from radius_arithmetic import U, log, positive, up

Q = 1 << 64
LAYERS = ((13369344, 24838, 45000), (5242880, 1556, 3180), (2621440, 101, 230))


def upper_log(a, b=1):
    return R(-log(b, a), U)


def outside_polynomial():
    # In q = 1-y, check the per-mark inequality after division by y.
    poly = [R(7, 256)] * 32
    for i in range(13):
        poly[i] += R(1, 8)
    poly[13] -= R(13, 8)
    poly[0] += 1 - R(84, 100)
    poly[1] -= R(72, 100)
    poly[2] -= R(28, 100)
    for left, right in [(0, 4), (4, 5), (5, 6), (6, 8)]:
        positive(poly, R(left, 8), R(right, 8))


def verify(n, k, m, B, h, region):
    w = m - h
    d = up(3 * n, w)
    T = 7 * d
    W = k // 4
    assert 0 < h <= k <= B < n // 2 and 32 < T and W > 0
    assert k < m and 4 * m + 10 < Q
    G = R(log(Q, (k + W) * d * d), U)
    P = upper_log(Q, W)
    price = R(log(Q * w, 91 * n * (k + W)), U)
    assert min(G, price) > 0
    # ln(2) is between .693 and .694 by 2 atanh(1/3).
    lower = sum(R(2, (2 * i + 1) * 3 ** (2 * i + 1)) for i in range(3))
    assert R(693, 1000) < lower and lower + R(2 * 9, 8 * 7 * 3**7) < R(694, 1000)
    fixed = 310 + upper_log(B - h + 1) + B * upper_log(272 * n, 100 * B) + P * (B - k)
    linear = upper_log(comb(B, h)) + P * (k - h)
    harmonic = R(694, 1000) * upper_log(2 * T - 1, 63)
    normalization = R(3000 * n, 693 * d)
    union = R(n, T) + (fixed / 32 + linear * harmonic + normalization) / G
    # An iid second hit may come from a repeated label.
    pairs = (fixed + 14 * linear + R(1000 * w, 693)) / price + R(91 * w, T)

    # Five-label bound with V = k/3, including the cost of repetitions.
    F = R(log(Q, k), U)
    A = upper_log(15 * n, k)
    assert A + upper_log(Q, k) / 3 < 64
    leading = 4 * F - 5 * A
    assert leading > 0
    r = R(28, 100)
    assert 6 * F - 10 * A - (10 * A - 7 * F)**2 / (4 * leading) >= 256 * r
    cost = k + (310 + R(5120 * m, T) + upper_log(k) + R(5000 * k, 3 * 693)) / 256
    x = R(h, B)
    margin = h * (x + r * x * (1 - x)) + R(84, 100) * w - cost - R(7, 8) * union - pairs / 8
    bound = (B - h + 1) * (T - 1)
    cap = 1 << (76 if k == 101 else 77)
    assert B <= region <= n
    assert 2 * (region - h + 1) * bound * comb(region, h) <= cap * comb(B, h)
    print(n, B, h, T, bound, region, "margin", int(margin))
    assert margin > 0
    return T - 32 + 2


def six_labels(n, k, m, B, region):
    """The reference and five further labels in section 5."""
    N = 128
    P = upper_log(Q, k)
    G = R(log(Q * m, 20 * k * n), U)
    assert 0 < 5 * G < 4 * P
    # Probability of exactly one marked object in four draws from N-2.
    assert 2 * 4 * 27 * 126**4 < 256 * 126 * 125 * 124 * 123

    def score(c):
        assert 0 <= c < N
        misses = N - 1 - c
        few = comb(misses, 5) + c * comb(misses, 4)
        pair = R(N - c, N) * (1 - R(few, comb(N - 1, 5)))
        common = R(5 * c * (c - 1), N * (N - 1))
        return P * common + G * pair

    q, rem = divmod(N * m, B)
    lhs = (B - rem) * score(q) + rem * score(q + 1)
    cost = 310 + 5 * k * P + m * (upper_log(272 * n, 100 * m) + 5 + R(1000, 693))
    assert lhs > cost
    cap = 1 << (76 if k == 101 else 77)
    assert m <= B <= region <= n
    assert 2 * 127 * comb(region, m) <= cap * comb(B, m)
    print(n, B, m, N - 1, region, int(lhs - cost))
    return 1


if __name__ == "__main__":
    total = 0
    outside_polynomial()
    rows = (
        (32700, 32717, 23960, 24846),
        (2160, 2182, 1500, 1565),
        (143, 172, 98, 115),
    )
    for (n, k, m), (B, wide, h, narrow) in zip(LAYERS, rows, strict=True):
        total += verify(n, k, m, B, k, wide)
        total += verify(n, k, m, k, h, narrow)
    for layer, (B, region) in zip(
        LAYERS, ((90000, 90060), (7400, 7470), (600, 700)), strict=True
    ):
        total += six_labels(*layer, B, region)
    assert total < 2**20
    print("trials", total)

"""Finite rational checks for the affine bounds in RadiusBinary.md."""

from fractions import Fraction as R
from math import comb, prod

from radius_arithmetic import U, log
from radius_harmonic import LAYERS, upper_log

Q = 2**64
# Field size -> (dimension, test length, 1000 x) by layer.
ROWS = {
    2: ((152, 23, 615), (116, 25, 631), (172, 32, 645)),
    4: ((91, 14, 449), (70, 17, 478), (106, 21, 500)),
    16: ((63, 11, 320), (49, 11, 351), (72, 12, 361)),
    256: ((47, 6, 210), (33, 6, 211), (41, 6, 173)),
    65536: ((30, 3, 90), (18, 3, 61), (22, 3, 35)),
}
ORIGINAL = ((100, 22, 612), (103, 26, 630), (101, 26, 630))


def independent(q, d, h):
    """Probability of linear independence for h uniform vectors."""
    return prod(1 - R(q**i, q**d) for i in range(h))


def check(layer, bits, q, row):
    n, k, m = layer
    rank, H, numerator = row
    x = R(numerator, 1000)
    limit = 2**bits * x**rank
    assert R(1, q) < x < 1 and limit >= 1
    W = k // 4
    price = upper_log(Q, W)
    product = R(1)
    weights = []
    bounds = []
    for h in range(1, H + 1):
        product *= x - R(1, q ** (h - 1))
        weight = -product / independent(q, h, h)
        assert weight > 0
        weights.append(weight)
        if h == 1:
            bound = k - 1
        else:
            directions = (q**h - 1) // (q - 1)
            gain = R(log(100 * Q * h * k, 272 * n * (k + W) * directions), U)
            assert 0 < gain < price
            bound = (310 + price * h * k) // gain
            assert bound >= h * k
        assert bound < n
        bounds.append(bound)

    for d in range(1, H + 1):
        if d < H and (q * x) ** d <= limit:
            continue
        coefficients = [weights[h - 1] * independent(q, d, h) for h in range(1, d + 1)]
        assert 1 - sum(coefficients) == x**d
        total = sum(c * b for c, b in zip(coefficients, bounds[:d], strict=True))
        if d == H:
            total += n * x**H
        else:
            # At full rank the marking fraction is at most 1/N.
            bound = bounds[d - 1]
            total += x**d * (bound + (n - bound) / limit)
        assert total < m, (k, q, d, float(total))
    print(k, "field", q, "dimension", rank, "bits", bits)
    return H - 1


def differences(layer, bits, t, factor):
    """Clear denominators in the lower bound on D_t / N at the list cap."""
    n, k, m = layer
    assert 1 <= t < k
    assert 2**bits * (comb(m, t) - factor * comb(k - 1, t)) > comb(n, t)
    print(k, "difference factor", factor, "at", t, "marks")


if __name__ == "__main__":
    tests = 0
    for i, layer in enumerate(LAYERS):
        old = (77, 77, 76)[i]
        bits = (112, 83, 116)[i]
        check(layer, old, 2, ORIGINAL[i])
        tests += max(0, ORIGINAL[i][1] - ROWS[2][i][1])
        for q, rows in ROWS.items():
            tests += check(layer, bits, q, rows[i])
        differences(layer, old, *((9, 185), (7, 117), (5, 68))[i])
        differences(layer, bits, *((13, 2208), (7, 150), (8, 919))[i])
    assert tests == 179

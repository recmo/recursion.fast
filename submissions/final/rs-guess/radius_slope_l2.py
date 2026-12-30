"""Directed rational checks for the average-coverage test in RadiusSlopeL2.md."""

from fractions import Fraction as R
from math import comb, factorial, isqrt

from radius_pivot import LAYERS, Q, lower
from radius_slope import exp_upper, upper

N, K, M = LAYERS[2]
T = 39000
P = R(M, N)
SCALE = 10**15
COVERAGE = R(855, 1000)
OFF_DIAGONAL = R(45, 10000) - R(1, M)


def exp_lower(x):
    return sum(x**i / factorial(i) for i in range(20))


def inverse_root_bound(a, d, refine):
    """Bound the mean reciprocal root over all predecessor counts."""
    minimum = (4 * a * (d - a) * M - d * d) / (4 * M * (M - 1))
    if not refine or d != 1 or a > R(51, M):
        return 1 / R(isqrt(minimum * SCALE**2 // 1), SCALE)

    assert a in (R(50, M), R(51, M))
    assert 37**2 * minimum >= 1
    shift = abs(2 * a - d) / (2 * (M - 1))
    for gap, left, right, cap, outside in ((4, 76, 100, 25, 22), (10, 58, 116, 51, 10)):
        r, l, h = (R(i, 100) for i in (gap, left, right))
        assert 1 - (1 + l) / exp_upper(l) < a - r
        assert 1 - (1 + h) / exp_lower(h) > a + r
        assert 1 - l / h + R(3, T) <= R(cap, 100)
        assert r > shift
        assert outside**2 * (minimum + (r - shift) ** 2 * R(M - 1, M)) >= 1
    assert 25 * 37 + 26 * 22 + 49 * 10 <= 100 * 20
    return R(20)


def slot_bound(d, terms):
    """Sum a positive combination of expected clipped fractions, scaled by p."""

    def penalty(refine):
        return (
            P
            * T
            * sum(
                weight * d * d * inverse_root_bound(a, d, refine) / 16
                for a, weight in terms
            )
        )

    def value(z):
        if z in (0, d):
            return sum(weight * min(z, a) for a, weight in terms)
        total = R(0)
        for a, weight in terms:
            radicand = (z - a) ** 2 + z * (d - z) / M
            root = R(isqrt(radicand * SCALE**2 // 1) + 1, SCALE)
            total += weight * (z + a - root) / 2
        return total

    # A knot at or above f_d(x) makes x a lower bound on its inverse.
    points = [(R(0), R(0))]
    for j in [*range(5, 201, 5), 250, 300, 400, 600]:
        x = R(j, 100)
        z = -R(((d + x) / exp_upper(x) - d) * SCALE // 1, SCALE)
        assert points[-1][0] < z < d and exp_upper(x) * (d - z) <= d + x
        loss = d + 1 - (d - z) * (x + 1 + 1 / (d + x))
        points.append((z, loss))
    points.append((R(d), R(d + 1)))
    values = [value(z) for z, _ in points]
    slopes = [
        (b - a) / (y[0] - x[0])
        for a, b, x, y in zip(values, values[1:], points, points[1:])
    ] + [0]
    assert all(a > b for a, b in zip(slopes, slopes[1:]))
    debit = sum(
        (a - b) * loss for a, b, (_, loss) in zip(slopes, slopes[1:], points[1:])
    )
    intercept = P * (T - 2) * values[-1] - debit * R(1000, 999)
    return intercept, penalty(True), penalty(False)


def check():
    assert (N, K, M) == (2621440, 101, 230)
    f, price = lower(R(Q, K + 18)), upper(R(Q, 18))
    r = 2 * P / 5
    odds = lower(r / (1 - r))
    pair = f + 2 * lower(P) + (T - 2) * lower(1 - r)

    def gain(x):
        return f * min(K, 2 * x) + odds * min(51, x) + lower(R(comb(max(x, 51), 51)))

    nodes = (0, 50, 51, 75, 105, 145, 185, M)
    slopes = [(gain(b) - gain(a)) / (b - a) for a, b in zip(nodes, nodes[1:])]
    assert slopes[1] > upper(R(52)) and slopes[-1] > 0
    weights = [a - b for a, b in zip(slopes, slopes[1:])]
    assert min(weights) > 0 and price > f > 0
    assert pair + (T - 2) * lower((1 - P) / (1 - r)) > slopes[-1]
    empty = (T - 1) * lower(1 - P) + lower(1 + (T - 1) * P)
    assert empty < 0 and T == 600 * 65
    union = 1 - R((1 - P) ** 600 * SCALE // 1, SCALE) ** 65
    s = COVERAGE
    linear = (
        (1 - s) * empty
        + s * pair
        + R(39, 100) * T * lower((1 - P) / (1 - r))
        - price * K * (T - 1) / N
        + 76 * (R(T, N) - (union - s) / 130)
        + slopes[-1] * (P * T - union - s)
    )
    late = slot_bound(
        1, [(R(j, M), w) for j, w in zip(nodes[1:-1], weights, strict=True)]
    )
    fresh = slot_bound(2, [(R(K, M), price - f)])
    intercept, refined, simple = (x + y for x, y in zip(late, fresh, strict=True))
    mean = linear + intercept - refined * OFF_DIAGONAL

    # Larger lists pay for a simpler, uniform bound on the reciprocal root.
    assert linear + intercept - simple * OFF_DIAGONAL > 1
    assert simple < 820 and pair - empty + R(156, 130) < 33
    assert R(T, N) - (union - s) / 130 > R(14, 1000)
    assert 2 * price + upper(r / (1 - r)) + R(156, 130) < 120
    assert 64 + (64 * K + M + 156) * R(T, N) < 500
    for bits, coverage, off, degree in ((116, 845, 35, 1), (156, 855, 20, 2)):
        bound = (
            1
            + R(14, 1000) * (bits - 76)
            - 33 * (s - R(coverage, 1000))
            - 820 * (R(off, 100000) - OFF_DIAGONAL)
        )
        assert bound > R(96 * degree + 10, 100)
        assert (
            64 * degree * T + 120 * R(3, 4000) * N + 310 + 20
            < R(96 * degree + 9, 100) * N
        )
        print(
            "L2 list bits",
            bits,
            "degree below",
            degree,
            "score above",
            bound // R(1, 1000),
            "per mille",
        )
    assert mean > R(106, 100)
    assert 64 + (64 * K + M + 76) * R(T, N) < 500
    assert R(1, 50000) - R(comb(T, 2), 2**76) > R(1, 2**20)
    assert 2 * price + upper(r / (1 - r)) + R(76, 130) < 120
    assert 64 * T + 120 * R(3, 4000) * N + 310 + 20 < R(105, 100) * N
    assert 3 * N // 4000 + 1 == 1967
    # Uniform thinning and the example with unused sites.
    for fraction, v in [
        (R(1), P * R(999, 1000)),
        (R(N - N // 1000, N), R(M, N - N // 1000)),
    ]:
        failure = R(-(-((1 - v) ** 600) * SCALE // 1), SCALE) ** 65
        assert fraction * (1 - failure * (1 + T * v / (1 - v))) > COVERAGE
    print("L2 score per site above", mean // R(1, 1000), "per mille")


if __name__ == "__main__":
    check()

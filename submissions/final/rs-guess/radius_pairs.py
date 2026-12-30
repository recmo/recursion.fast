"""Directed moment and thinning bounds for RadiusPairs.md."""

from fractions import Fraction as R
from math import comb

from radius_colors import LAYERS, power, prices, slot_sums
from radius_slope import exp_upper


def verify(layer, row):
    n, k, m = layer
    price, cut, budget, fee, degree, b = row
    budget = R(budget, 100)
    degree = R(degree, 1000)
    p = R(m, n)
    t, j = 2 * round(R(31, 20) / p), 2 * round(R(11, 20) / p)
    y = 2 * p
    assert bool(b) == (k == 101)
    gap = R(13 if b else 10, 100)
    h = k // 2
    F, P, O, _U, beta, bonus, e, pair, slope = prices(k, m, p, t)
    assert 4 < j < t and y < 1
    # Lower curvature bound for the two-hit probability.
    r = t - 3
    assert sum(comb(r, i) * R(2, r) ** i for i in range(6)) > R(100, 14)
    ordinary, _ = slot_sums(p)
    tail, segment = slot_sums(y)
    s = ordinary(t)[0]
    flag = ordinary(j)[1]
    weight = pair - e + R(b, m - k + 1)
    H = P - F / 2
    base = e + weight * s + slope * t * R(39, 100) - flag - P * k * (t - 1) / n
    base += b * (R(t, n) - R(1, m - k + 1)) - H * j / n
    # Replacing the sum through the random switch time by its tangent.
    base -= H * y * y * j / 4
    bend = H * (p * j) ** 2 + R(7, 100) * weight * (p * t) ** 2 + (p * j) ** 2 / 2
    print(k, t, j, "base", float(base), "bend", float(bend))

    def credit(c):
        v = c * (2 - c)
        odds = y / (1 - y)

        def means(i, side, switched=None):
            u = tail(i)[side]
            one = i * odds * power(y, i)[side]

            def clip(x, q, g):
                return (min(x, q - g) + min(x, q + g)) / 2

            a = clip((1 + v) * u, R(k, m), gap)
            z = clip((1 + v) * u + (2 * c * one if switched else 0), R(k, m), gap)
            f = clip(v * u, R(h, m), gap / 2)
            if switched is not None:
                return H * z
            return (F / 2 + O) * a + H * z + bonus * f + beta * v * u

        def total(a, b, q, g):
            def at(level):
                return segment(0, j // 2, a, b, level) + segment(
                    j // 2, t // 2, a, 0, level
                )

            return y * (at(q - g) + at(q + g)) / 2

        a = total(1 + v, 0, R(k, m), gap)
        z = total(1 + v, 2 * c, R(k, m), gap)
        f = total(v, 0, R(h, m), gap / 2)
        value = base + (F / 2 + O) * a + H * z + bonus * f
        value += beta * v * (y * (t // 2) - 1 + power(y, t // 2)[0] - tail(t // 2)[1])

        def tangent(side):
            # Only the switched term uses a centered upper tangent.
            return p * (
                t * means(t // 2, side)
                + j
                * (
                    means(j // 2, side, True)
                    - (
                        means(j // 2, 1 - side, False)
                        + means(j // 2 - 1, 1 - side, False)
                    )
                    / 2
                )
            )

        return value, tangent(0), tangent(1)

    scores = [credit(R(i, 10)) for i in range(11)]

    def cross(i, j):
        return tuple(
            (i * a + (10 - i) * b) / 10
            for a, b in zip(scores[j], scores[10 - j], strict=True)
        )

    bounds = [cross(i, i) for i in range(6)]
    for i in range(5):
        bounds.append(
            tuple(
                (a + b) / 2
                for a, b in zip(cross(i, i + 1), cross(i + 1, i), strict=True)
            )
        )

    def margin(data, loss=0):
        val, l, h = data
        return (
            val
            + loss
            - max((l + loss - price) ** 2, (h + loss - price) ** 2) / (4 * 12)
        )

    floor = min(min(map(margin, bounds)), margin(scores[0], 26))
    assert 0 < beta < 2 and weight > 0 and bonus <= -2 * O
    assert floor - base - H * y * y * j / 4 + 3 * (12 + H * (p * j) ** 2) >= price
    # Unit coefficient of the input excess of the second factorial moment.
    mu = m * p
    pairs = R((m * (m - 1)) ** 2, n * (n - 1))
    corr = p * t * (4 * (P + O) + 2 * bonus) / (16 * gap)

    def cost(u):
        moment = pairs * (1 + u)
        if cut == 1:
            excess = moment
        else:
            assert R(1, 2) < mu < cut
            excess = cut**2 * (moment + mu - mu**2) / (4 * mu * (cut - mu))
        residual = (
            R(cut, m) * (1 + 8 * p * (1 + u / 2)) + R(2 * (t - 1), m * m) * excess
        )
        return (bend + 12) * u / 2 + corr * residual

    print(
        "bits",
        b or 77,
        "floor",
        float(floor),
        "cost",
        float(cost(0)),
        float(cost(1) - cost(0)),
    )
    assert floor - cost(0) > budget + R(1, 1000)
    assert 0 < cost(1) - cost(0) < fee
    if not b:
        assert P * (t - 1) / n <= degree
    assert t * m < 4 * n and b * t < 3 * n and P < 64 and e < 0 and pair < F
    assert 256 * (R(comb(t, 2), 2 ** (b or 77)) + R(1, 2**20)) < R(1, 2000)
    assert R(n, 2000) - 20 > 310


if __name__ == "__main__":
    x = R(336, 100)
    assert exp_upper(x) < 1 + x + x**2 / 2 + x**3 / 2
    assert x**2 / (2 + 2 * x + x**2 + x**3) < R(195, 1000)
    # tangent, intersection cut, budget (hundredths), excess fee,
    # degree fee (thousandths), identity credit
    rows = (
        (81, 167, 41, 55, 4, 0),
        (75, 3, 117, 37, 55, 0),
        (71, 1, 54, 36, 0, 76),
        (71, 1, 102, 36, 0, 116),
        (71, 1, 150, 36, 0, 156),
    )
    assert sum(1 + (10 * a // d if d else 0) for _, _, a, _, d, _ in rows) < 1024
    for layer, row in zip((*LAYERS, LAYERS[-1], LAYERS[-1]), rows, strict=True):
        verify(layer, row)

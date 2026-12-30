"""Rational endpoint and interval certificates for RadiusPivot.md §5."""

from fractions import Fraction as R
from math import comb
from radius_arithmetic import U, log
from radius_harmonic import LAYERS

n, k, m = LAYERS[0]
p = R(m, n)
lo, hi = p * R(97, 100), p * R(103, 100)
first, last, s = 1238, 1327, 1267
a, h = R(442692, 10**6), R(879, 10**7)
b = R(133845, 10**6)
rate, base = R(138, 10**6), R(236, 1000)


def A(t):
    return a - h * (t - s)


def lam(t):
    return base + rate * (t - s)


def z(t):
    return (R(t, 380) - 1) * R(380, 379) ** t + 1 - R(comb(t, 2), 379**2)


def log64(x):
    return R(log(x.numerator, x.denominator), 64 * U)


def P(t, y):
    v = (1 - y) ** (t - 2)
    return (v * (1 - y) ** 2, v * t * y * (1 - y), v * comb(t, 2) * y * y)


def H(t, y):
    u, v, _ = P(t, y)
    return t * y - 2 + 2 * u + v


def F(t, y):
    return A(t) * (1 - sum(P(t, y))) + (lam(t) - b) * H(t, y)


def M(t):
    return n * (F(t + 1, p) - F(t, p)) - k * (lam(t + 1) * t - lam(t) * (t - 1))


def drift_values(t, y):
    w = h - (lam(t + 1) - b) * y
    return (w + 2 * rate, w + rate, h + A(t + 1) * y)


def diff(v):
    return (v[1] - v[0], v[2] - v[1], -v[2])


def dot(x, y):
    return sum(u * v for u, v in zip(x, y, strict=True))


def curvature_terms(t, y):
    v = drift_values(t, y)
    g = diff((-(lam(t + 1) - b),) * 2 + (A(t + 1),))
    return [(t - 1) * r + 2 * (u + y * e) for r, u, e in zip(diff(diff(v)), g, diff(g))]


class Interval:
    def __init__(self, x, y=None):
        if isinstance(x, Interval):
            self.a, self.b = x.a, x.b
        else:
            self.a, self.b = x, x if y is None else y
        assert self.a <= self.b

    def __neg__(self):
        return Interval(-self.b, -self.a)

    def __sub__(self, o):
        return self + -Interval(o)

    def __rsub__(self, o):
        return Interval(o) + -self

    def __mul__(self, o):
        v = Interval(o)
        a = [i * j for i in [self.a, self.b] for j in [v.a, v.b]]
        return Interval(min(a), max(a))

    __rmul__ = __mul__

    def __add__(self, o):
        v = Interval(o)
        return Interval(self.a + v.a, self.b + v.b)

    __radd__ = __add__


def probs(t, y):
    # Binomial probabilities at 0,1,2 decrease in both arguments.
    assert t.a * y.a > 2 and y.b < 1
    return tuple(Interval(b, a) for b, a in zip(P(t.b, y.b), P(t.a, y.a)))


t = Interval(first, last - 1)
y = Interval(lo, hi)
v = drift_values(t, y)
f = dot(probs(t - 1, y), diff(v))
V = (
    dot(probs(t, y), [r * r for r in v])
    - dot(probs(t, y), v) * dot(probs(t, y), v)
    - t * y * (1 - y) * f * f
)
# Sum covariance squares bounded by k * n * E y^2 (including iid repeats).
bound = k * n * (lo**2 + hi**2) / 2 + 1


def var(f, V, t, bound):
    return t * m * m * (f.b - f.a) ** 2 / 4 + bound * V.b / (lo * (1 - lo)) ** 2


# Grid prior. Bound the slope error across the entire interval.
slope = z(s + 1) / z(s)
assert log64(slope) >= h - R(3, 10**9) and -log64(1 / slope) <= h + R(3, 10**9)
assert log64(R(4 * (1 << 64), 379**2 * k) / z(s)) >= a + 60 * R(3, 10**9)
assert b >= -log64(R(1, 379))
assert last * (m - k) + k >= 2 * n and (last - first + 1) <= 128
assert comb(last, 2) * n < 1 << 77 and m * m < 1 << 77

# Chords at the endpoints. F is concave in y on the frequency band.
assert (first - 3) * lo * A(last) > 2 * (1 - lo) * (A(last) + lam(last) - b)
assert lam(first) > b > 0 and A(last) > 0


def endpoint(t):
    return n * (log64(R(1, 5)) + (F(t, lo) + F(t, hi)) / 2) - lam(t) * (t - 1) * k - 5


assert (endpoint(first) + endpoint(last)) / 2 > 30900
assert n * (H(first, lo) + H(first, hi)) / 2 - (first - 1) * k < -470000

# Mean drift at p is convex by the discrete second difference.
assert (first - 2) * lo > 2
second = p * p * dot(probs(t, Interval(p)), diff(diff(drift_values(t + 2, p))))
second += 2 * p * dot(probs(t, Interval(p)), diff((-rate * p, -rate * p, -h * p)))
assert second.a > 0 and max(M(first), M(last - 1)) < 21
assert M(s) - 60 * abs(M(s + 1) - M(s)) > 0
# Second derivative of the individual mean drift in y.
curvature = t * dot(probs(t - 2, y), curvature_terms(t, y))
assert max(-curvature.a, curvature.b) < 160
assert 21 + 80 * n * (hi - p) ** 2 < 35

# Initial excess. Its random part per site is (2-X)_+.
u, o, _ = probs(Interval(first), y)
g = sum(probs(Interval(first - 1), y)[:2])
D = 4 * u + o - (2 * u + o) * (2 * u + o) - first * y * (1 - y) * g * g
assert lam(last) * (m - k) < 4950
for cap, step, initial, goal in ((bound, 375, 4950, 4000), (300**2, 130, 200, 19000)):
    assert var(f, V, last, cap) + 35**2 < step**2
    assert var(g, D, first, cap) * lam(first) < initial * 4 * 470000
    floor = 30900 - R(last - first, 2) * step - 4950 - initial - 1
    assert floor > goal
    print("triple-site dimensions", goal, "lower bound", floor)

"""Directed rational checks for RadiusOrder.md."""

from fractions import Fraction as R
from math import comb

from radius_arithmetic import U, log, up
from radius_harmonic import LAYERS, upper_log
from radius_pivot import COVER, RATE, START

Q = 1 << 64
# Rank limits at original and enlarged caps, then coverage rank.
ROWS = ((21, 28, 216), (19, 26, 285), (9, 15, 26))
SMALL = (
    (4, 5),
    (7, 8),
    (9, 18),
    (14, 70),
    (64, 330),
    (256, 1050),
    (600, 2250),
    (1400, 4000),
    (2400, 6200),
    (4000, 9000),
    (6100, 11500),
    (8600, 14000),
    (12000, 17000),
    (15000, 18900),
)


def ranks(layer, top):
    n, k, m = layer
    M = up(n - k + 1, m - k + 1)
    for r in range(2, top + 1):
        if k == 24838:
            L, a = up(7 * r, 2), max(R(7, 2), R(r * (960 + 6 * r), 1000))
        elif k == 1556:
            L, a = up(27 * r, 10), max(R(10 + r, 4), R(r * (950 + 22 * r), 1000))
        else:
            L, a = SMALL[r - 2]
            a = R(a)
        M = up(M * a.numerator, a.denominator)
        yield r, M, min(M, 2 ** (17 if k == 101 else 16)), L, a


def flat_margin(layer, r, T, L, a):
    n, k, m = layer
    W = k // 4
    P = upper_log(2 * Q, W)
    assert r < L < T and a > 1
    # Sum over doubling intervals. Only the intercept depends on h.
    fixed = R(n, T)
    slope = R(0)
    l = L
    while l < T:
        b = min(T, 2 * l)
        D = up(n * l * l, 2 * r * (k + l))
        G = R(log(Q, (k + W) * D), U)
        assert G > 0
        length = R(1, l) - R(1, b)
        harmonic = R(694, 1000) * upper_log(b, l)
        cost = R(1000 * n * (b - l), 2 * D * 693)
        fixed += (317 * length + P * r * harmonic + cost) / G
        slope += P * r * length / G
        l = b
    # Round up the probability of missing a site to keep the powers small.
    miss = up((a.numerator - a.denominator) ** L << 64, a.numerator**L)
    scale = a * (1 - R(miss, 2**64)) / L
    return min(scale * (m - h) - fixed - slope * (k - r - h) for h in (0, k - r))


def check(layer, row, t, coverage, rate):
    n, k, _ = layer
    base, top, forced = row
    W = k // 4
    P = upper_log(2 * Q, W)
    trials = 0
    caps = {
        24838: {21: 77, 27: 106, 28: 111},
        1556: {19: 77, 21: 83, 26: 109},
        101: {9: 76, 11: 110, 12: 116, 15: 153},
    }[k]
    assert (base, top) == (min(caps), max(caps))
    margins = []
    for r, M, T, L, a in ranks(layer, top):
        gap = flat_margin(layer, r, T, L, a)
        assert gap > R(2, 100), (k, r, float(gap))
        margins.append(gap)
        trials += (T - L) * (k - r + 1)
        if r in caps:
            assert M < 2 ** caps[r]
            print(
                "dimension",
                k,
                "rank",
                r,
                "bound",
                M,
                "bits",
                M.bit_length(),
                "minimum margin in thousandths",
                int(min(margins) * 1000),
            )
    # At t0 the same prefix as the pivot argument has many double hits.
    price = R(log(4 * Q, (k + W) * comb(t, 2)), U)
    assert price > 0
    budget = price * n * coverage / 1000 - n * upper_log(5) - 370
    assert (k + 1) * (k * t + 1) <= 1 << 60
    assert forced <= min(k, t)
    assert budget > P * (forced - 1) * (k + t - forced)
    rank, edits = {24838: (100, 2600000), 1556: (130, 900000), 101: (12, 430000)}[k]
    support = edits * upper_log(272 * k * t, 100 * edits)
    assert 0 < edits < k * t
    assert rank < min(k, t)
    assert budget > P * (rank * (k + t - 1 - rank) + edits) + support
    print("coverage rank", forced, "edits to reach rank", rank, "exceed", edits)

    # Leading coefficient filtration for the full correction space.
    minimum = 1 + rate * t
    rank, low, high = {
        24838: (6, 4577, 9787),
        1556: (45, 291, 1739),
        101: (351, 0, 45),
    }[k]

    def cost(r, degree_sum):
        return P * (r * (k + t - 1) + (t - 2) * degree_sum) + r * upper_log(2 * k)

    assert (rank - 1) * k < minimum or cost(
        rank - 1, (rank - 1) * k - minimum
    ) < budget + 60
    assert rank * k - minimum == high
    assert low == 0 or cost(rank, low) < budget + 60
    print(k, "dimension", minimum, "rational rank at least", rank)
    return trials


def families(layer, sparsity, rotated, binary):
    """Three applications of the same two-group root bound."""
    n, k, m = layer
    W = k // 4
    total = 0
    for name, e, h, L, shared, cost in (
        ("coefficients", sparsity, 0, 1, 0, 1),
        ("cyclic shifts", rotated, 0, 3, k, 2),
        ("divisors", k - up(98 * k, 100), up(98 * k, 100), 15, k, 2 * k),
    ):
        w = m - h
        d = up(2 * n, w)
        T = 10 * d
        G = R(log(Q, (k + W) * d * d), U)
        fixed = 310 + shared * upper_log(cost * Q, W)
        per_slot = (
            upper_log(k + 1)
            + upper_log(comb(k, e))
            + e * upper_log((2 if shared else 1) * Q, W)
        )
        if name == "coefficients":
            # A common basis from a fixed library. Each slot sends an
            # edit support and the binary coordinates of its remainder.
            fixed += 64
            per_slot, rank_floor, edits, edited_floor = binary
            P = upper_log(Q, W)
            for support, rank in ((e, 0), (0, rank_floor), (edits, edited_floor)):
                assert 0 <= support <= e
                assert (
                    2 * upper_log(k + 1)
                    + upper_log(comb(k, support))
                    + P * support
                    + (k + P) * R(rank, 100)
                    <= per_slot
                )
        # Intersections with replacement, including the diagonal.
        rho = (k - 1 + R(m - k + 1, T) - R(h * h, k)) / w
        assert 0 < rho < 1 and 0 < e < k // 2 and G > 0
        scale = sum((1 - rho) ** i for i in range(L)) / L
        harmonic = R(694, 1000) * upper_log(2 * T - 1, 2 * L - 1)
        margin = (
            G * (scale * w - R(n, T))
            - fixed / L
            - per_slot * harmonic
            - R(3000 * n, 693 * d)
        )
        assert margin > 0
        print(name, k, T, e, "margin", int(margin))
        total += T - L
    return total


if __name__ == "__main__":
    # ln 2 via 2 atanh(1/3).
    partial = sum(R(2, (2 * i + 1) * 3 ** (2 * i + 1)) for i in range(3))
    assert R(693, 1000) < partial and partial + R(2 * 9, 8 * 7 * 3**7) < R(694, 1000)
    total = sum(
        check(*args) for args in zip(LAYERS, ROWS, START, COVER, RATE, strict=True)
    )
    # Slot budget, binary rank in hundredths, edits, remaining rank in hundredths.
    binary = ((129000, 518, 1000, 287), (7400, 457, 50, 266), (403, 242, 3, 121))
    total += 128 * (
        6
        + sum(
            families(*args)
            for args in zip(LAYERS, (2200, 120, 6), (330, 23, 1), binary, strict=True)
        )
    )
    assert total < 2**36
    print("units of 2^-317", total)

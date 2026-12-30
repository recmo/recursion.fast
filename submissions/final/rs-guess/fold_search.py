"""Numerical lower screen for folding schedules. See FoldSearch.md for assumptions."""

from functools import cache
from math import ceil, exp, factorial, log, log2
from typing import NamedTuple

import numpy as np

import grades
import joint

BLOCK = 1 << 17
TREE = 548  # in BLOCK units, before the one-node correction per tree
PAYLOAD = 346112
TRIALS = 28_300_000
# The separate fixed costs include a 97-coefficient low polynomial in the reference.
CORE = 8232 - 3 * (96 + 55 * 16) - 97 * 16


class Bound(NamedTuple):
    k: int
    blocks: int
    m: int
    bits: int


PAPER = tuple(
    Bound(*x)
    for x in (
        (26630, 64, 107500, 65),
        (24838, 64, 100068, 65),
        (24838, 96, 62500, 77),
        (24838, 96, 64000, 81),
        (24838, 96, 67200, 80),
        (24838, 96, 69000, 80),
        (24838, 96, 70000, 80),
        (24838, 102, 66160, 95),
        (24838, 116, 90500, 77),
        (10867, 108, 42800, 73),
        (1556, 46, 5600, 77),
        (1556, 46, 5880, 77),
        (1556, 46, 6000, 77),
        (1556, 46, 6100, 77),
        (1556, 40, 5450, 101),
        (1556, 41, 5535, 122),
        (681, 41, 3260, 76),
        (101, 19, 510, 76),
        (101, 21, 590, 76),
        (101, 20, 527, 81),
        (101, 20, 497, 134),
        (97, 20, 493, 84),
        (101, 20, 489, 176),
        (93, 20, 481, 77),
        (5434, 108, 32000, 71),
        (2717, 108, 16800, 71),
        (341, 38, 2350, 71),
        (171, 38, 1350, 71),
        (13, 19, 132, 72),
        (6210, 102, 41000, 96),
        (3105, 102, 22500, 106),
        (389, 40, 3170, 74),
        (195, 40, 1740, 74),
        (26, 20, 225, 90),
        (26, 19, 225, 72),
        (26, 20, 228, 82),
        (13, 20, 138, 104),
        (13, 20, 142, 73),
        (10, 20, 139, 71),
        (9, 20, 138, 58),
        (8, 20, 137, 46),
        (7, 20, 136, 35),
        (6, 20, 135, 25),
        (5, 20, 134, 17),
    )
)


def samples(k, bits, f, price_bits=23):
    # Relax all group prices independently, retaining the mandatory per-fold mass.
    s = ceil((2 * (bits + 20) + 256) / 112)
    counts = []
    for j in range(f):
        s = max(
            s,
            ceil(
                (3 * bits + (4 + j) * (128 - price_bits) - 1)
                / (128 - log2(k + f - 1 - j))
            ),
        )
        counts.append(s)
    return tuple(counts)


def overhead(f, counts):
    return 96 + 16 * (4 * f + sum(counts) + counts[-1])


def hashes(w):
    return 2 + (37 + 16 * w) // 136


def ticket(n, m, q):
    return min(
        joint.U,
        (1895 << (64 + 40 * q)) // (((m + 20) * ((joint.R + n - 1) // n)) ** q << 139),
    )


def widths(n, m, q, t):
    return tuple(
        max(229, grades.required_bits(m + 20, q, t, r, 1600))
        for r in range((n - 1).bit_length())
    )


def moment(n, q, row, theta):
    """E exp(-theta * path bytes), uniform sampling, ignoring byte rounding."""
    # EGF with no constant term. At each node normalize by its own leaf count.
    leaf = np.array([0.0] + [1 / factorial(j) for j in range(1, q + 1)])
    powers = np.arange(q + 1)

    @cache
    def tree(size, depth):
        if size == 1:
            return leaf
        h = (size - 1).bit_length()
        left = min(1 << (h - 1), size - (1 << max(0, h - 2)))
        right = size - left
        a = tree(left, depth + 1) * (left / size) ** powers
        b = a if left == right else tree(right, depth + 1) * (right / size) ** powers
        return np.convolve(a, b)[: q + 1] + (a + b) * exp(-theta * row[-1 - depth] / 8)

    return tree(n, 0)[q] * factorial(q)


THETA = 0.015


@cache
def path(blocks, m, q):
    n = blocks * BLOCK
    t = ticket(n, m, q)
    if not t or t < joint.U / 6_150_000:
        return None
    row = widths(n, m, q, t)
    if ((33 << 51) * t + 4440) << 139 > 295 << min(row):
        return None
    # Uniform approximation corrected for the largest 40-bit cell.
    mgf = moment(n, q, row, THETA) * (ceil(joint.R / n) * n / joint.R) ** q
    return -log(mgf * t / joint.U) / THETA


@cache
def options(b):
    ans = []
    for blocks in range(1, b.blocks + 1):
        for q in range(4, 25):
            p = path(blocks, b.m, q)
            if p is not None:
                ans.append((blocks, q, p))
    return ans


class Pick(NamedTuple):
    w: int
    f: int
    k: int
    b: Bound
    blocks: int
    q: int
    live: tuple


def pareto(rows):
    best = float("inf")
    for budget, (cost, trace) in sorted(rows.items()):
        if cost < best:
            best = cost
            yield budget, cost, trace


@cache
def layers(k, w, last, f, catalog):
    result = {}
    for b in catalog:
        if b.k < k:
            continue
        live = samples(k, b.bits, f)
        fee = overhead(f, live)
        for blocks, q, p in options(b):
            budget = blocks * hashes(w)
            cost = fee + 16 * (w - int(last)) * q + p
            if budget not in result or result[budget][0] > cost:
                result[budget] = cost, Pick(w, f, k, b, blocks, q, live)
    return tuple(pareto(result))


def pack(shape, catalog=PAPER, specified=None):
    """Optimistic packing. A layer may zero-pad independently at each switch."""
    # States sharing a low length have identical continuation choices.
    states = {PAYLOAD: {0: (0.0, ())}}
    for i, f in enumerate(shape):
        last = i == len(shape) - 1
        future = {}
        choices = [specified[i]] if specified else range(2 ** (f - 1) + 1, 2**f + 1)
        for length, prior in states.items():
            prev = list(pareto(prior))
            for w in choices:
                low = ceil(length / w)
                k = low + (4 if i else 6)
                if last and low < 9:
                    continue
                new = future.setdefault(low, {})
                for work, c, choice in layers(k, w, last, f, catalog):
                    for budget, subtotal, trace in prev:
                        used = work + budget
                        if used > TREE:
                            break
                        val = subtotal + c
                        if used not in new or val < new[used][0]:
                            new[used] = val, trace + (choice,)
        states = {l: s for l, s in future.items() if s}
    L = len(shape)
    adjustment = CORE - L * log(TRIALS / L) / THETA
    return min(
        (
            (adjustment + 16 * l + c, b, t)
            for l, s in states.items()
            for b, c, t in pareto(s)
        ),
        default=(float("inf"), 0, ()),
    )


def report(shape, result):
    score, work, trace = result
    print(
        "/".join(map(str, shape)),
        round(score, 2),
        work,
        [(r.w, r.k, r.b.m, r.b.bits, r.blocks, r.q, r.live) for r in trace],
        flush=True,
    )


if __name__ == "__main__":
    report((4, 4, 4), pack((4, 4, 4), specified=(14, 16, 16)))
    for shape in ((4, 4, 4), (4, 5, 3), (5, 4, 3), (5, 5), (5, 6), (4, 4, 3, 2)):
        report(shape, pack(shape))

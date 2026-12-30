"""Directed lower bound on mean bytes for the catalog model in FoldSearch.md."""

from functools import cache
from math import comb

from fold_search import (
    BLOCK,
    CORE,
    PAPER,
    PAYLOAD,
    TRIALS,
    Pick,
    overhead,
    report,
    ticket,
    widths,
)
from joint import R, U

S = 1 << 64
QMAX = 28
BINOM = [[comb(i, j) for j in range(i + 1)] for i in range(QMAX + 1)]


@cache
def factor(g):
    """S times 2^(-g/360), rounded up."""
    lo, hi = 0, S
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**360 << g >= S**360:
            hi = mid
        else:
            lo = mid
    return hi


def moments(n, row, q):
    """Upper bound S times the unnormalized tuple sum for draws 1 through q."""

    @cache
    def tree(size, depth):
        if size == 1:
            return [0] + [S] * q
        h = (size - 1).bit_length()
        left = min(1 << (h - 1), size - (1 << max(h - 2, 0)))
        a = tree(left, depth + 1)
        b = tree(size - left, depth + 1)
        z = factor(row[-depth - 1])
        values = [0]
        for i in range(1, q + 1):
            v = (a[i] + b[i]) * z
            v += sum(BINOM[i][j] * a[j] * b[i - j] for j in range(1, i))
            values.append((v + S - 1) // S)
        return values

    return tree(n, 0)


def log_floor(x, y):
    # floor(45 log2(x/y)) in bytes.
    a, b = x**45, y**45
    v = a.bit_length() - b.bit_length()
    return v - int((a << max(0, -v)) < (b << max(0, v)))


@cache
def path_rates(blocks, m, relax):
    n = blocks * BLOCK
    # For any f in 1..6 the surcharge 16+f is at least 17.
    # Relax shortening by h<=45, allowing its effect on grades for free.
    cheap = (m * (100 - relax)) // 100 - 3
    start = next(
        (q for q in range(1, QMAX + 1) if ticket(n, cheap, q) * 6_200_000 >= U), None
    )
    if start is None:
        return ()
    # Grade lower bound monotone in q, allowing arbitrary ticket reductions.
    row = widths(n, m + 47, start, 0)
    vals = moments(n, row, QMAX)
    return tuple(
        (
            q,
            log_floor(
                S * U * R**q,
                TRIALS * ticket(n, cheap, q) * vals[q] * ((R + n - 1) // n) ** q,
            ),
        )
        for q in range(start, QMAX + 1)
    )


@cache
def prices(b, w, last, relax):
    return min(
        (p + 16 * (w - int(last)) * q, n, q)
        for n in range(1, b.blocks + 1)
        for q, p in path_rates(n, b.m, relax)
    )


@cache
def minimum_live(k, b, f):
    s = (2 * (b + 20) + 256 + 111) // 112
    live = []
    for j in range(f):
        while (k + f - 1 - j) ** s << (3 * b + (4 + j) * 105 - 1) > 1 << (128 * s):
            s += 1
        live.append(s)
    return tuple(live)


@cache
def edge(length, w, first, last, relax):
    k = (length + w - 1) // w + (6 if first else 4)
    f = (w - 1).bit_length()
    best = None
    for b in PAPER:
        extra = max(0, k - b.k)
        # One block already forces a larger price at small dimensions.
        price = max(3, (BLOCK // (b.m + 61)).bit_length() - 1)
        if b.bits + price * extra > 200:
            continue
        p, n, q = prices(b, w, last, relax)
        live = minimum_live(k, b.bits + price * extra, f)
        val = p + overhead(f, live)
        if best is None or val < best[0]:
            best = val, Pick(w, f, k, b, n, q, live)
    return best


@cache
def chain(length, left, first=True, relax=0, shape=()):
    if not left:
        return 16 * max(length, 9), ()
    best = 10**10, ()
    for w in range(2, 65):
        if shape and (w - 1).bit_length() != shape[0]:
            continue
        e = edge(length, w, first, left == 1, relax)
        if e is None:
            continue
        rest, trace = chain((length + w - 1) // w, left - 1, False, relax, shape[1:])
        if e[0] + rest < best[0]:
            best = e[0] + rest, (e[1],) + trace
    return best


if __name__ == "__main__":
    for relax in (0, 10, 15, 20, 25):
        print("discount", relax, flush=True)
        for count in range(1, 5):
            val, trace = chain(PAYLOAD, count, relax=relax)
            report(tuple(r.f for r in trace), (val + CORE, 0, trace))
        if not relax:
            for shape in ((4, 5, 3), (5, 4, 3), (5, 6), (4, 4, 3, 2)):
                val, trace = chain(PAYLOAD, len(shape), shape=shape)
                report(shape, (val + CORE, 0, trace))
        edge.cache_clear()
        chain.cache_clear()

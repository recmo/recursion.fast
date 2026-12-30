"""Reprice per-fold live probe counts and run paired three-layer holdouts."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import ceil, log2
import sys

import numpy as np

import joint
import stopping
from fold_border import minimum_live
from fold_search import BLOCK, CORE, PAPER, TREE, hashes, overhead, ticket, widths
from joint import UNIT, Q, U
from radius_tail import S, tail, unfinished


def reserve(k, b, live, g, cuts):
    v = Fraction(1, Q**2)
    for j, (s, c) in enumerate(zip(live, cuts, strict=True)):
        t = (c + 2) * Q
        v += (
            Fraction(
                Q**2
                * (Q**2 - 1)
                * (Q**2 - 2)
                * (1 << (3 * b))
                * (k + len(live) - 1 - j) ** s,
                t * (t - 1) * (t - 2 * Q) * Q**s,
            )
            * Fraction(Q, g) ** j
        )
    return v * Q / g


@cache
def probes(k, b, live):
    f = len(live)
    assert 2 * (b + 20) + 256 <= 112 * live[0] and list(live) == sorted(live)

    def at(g):
        a = [
            2.0
            ** (
                (
                    3 * b
                    + (4 + j) * 128
                    + s * (log2(k + f - 1 - j) - 128)
                    - (j + 1) * log2(g)
                )
                / 4
            )
            for j, s in enumerate(live)
        ]
        return f * g + sum(a) ** (4 / 3), a

    lo, hi = 1, 2
    while at(2 * hi)[0] < at(hi)[0]:
        hi *= 2
    hi *= 2
    while hi - lo > 6:
        x, y = (lo * 2 + hi) // 3, (lo + 2 * hi) // 3
        if at(x)[0] < at(y)[0]:
            hi = y
        else:
            lo = x

    def realize(g):
        a = at(g)[1]
        cuts = tuple(max(1, ceil(z * sum(a) ** (1 / 3))) for z in a)
        assert reserve(k, b, live, g, cuts) <= 1
        return f * g + sum(cuts) + 2 * f, g, cuts

    return min(map(realize, range(lo, hi + 1)))


def frontier(k, b, f, last):
    base = minimum_live(k, b, f)
    # Allow missing and simultaneous fresh probes.
    candidates = []
    for live in product(*(range(v, v + 3) for v in base)):
        if tuple(sorted(live)) != live or (last and live[-1] < 9):
            continue
        work, g, cuts = probes(k, b, live)
        candidates.append((overhead(f, live), work, live, g, cuts))
    best = 10**30
    for v in sorted(candidates):
        if v[1] < best:
            yield v
            best = v[1]


# w, proved dimension ceiling, m, bits, blocks, q
BASE = (
    (14, 24838, 62500, 77, 96, 14),
    (16, 1556, 5600, 77, 46, 11),
    (16, 101, 510, 76, 19, 9),
)
SIMPLE = (
    (14, 24838, 64000, 81, 96, 14),
    (16, 1556, 5600, 77, 46, 11),
    (16, 101, 590, 76, 19, 9),
)
SPARSE = (
    (14, 24838, 67200, 80, 96, 14),
    (16, 1556, 5880, 77, 46, 11),
    SIMPLE[2],
)
RECOVERED = (
    (14, 24838, 69000, 80, 96, 15),
    (16, 1556, 6000, 77, 46, 11),
    SIMPLE[2],
)
WIDE = (
    (14, 24838, 70000, 80, 96, 15),
    (16, 1556, 6100, 77, 46, 11),
    SIMPLE[2],
)
ALT = (
    (14, 24838, 62500, 77, 96, 14),
    (17, 1556, 5600, 77, 41, 11),
    (8, 681, 3260, 76, 32, 11),
)


NARROW = (
    (14, 24838, 62500, 77, 94, 14),
    (19, 1556, 5600, 77, 38, 11),
    (8, 171, 1350, 71, 38, 9),
)


def run(plan, price, ns=50000):
    ks = {
        BASE: (24838, 1556, 101),
        SIMPLE: (24838, 1556, 101),
        SPARSE: (24838, 1556, 101),
        RECOVERED: (24838, 1556, 101),
        WIDE: (24838, 1556, 101),
        ALT: (24838, 1468, 187),
        NARROW: (24838, 1316, 168),
    }[plan]
    assert sum(hashes(w) * n for w, _, _, _, n, _ in plan) <= TREE
    layers = []
    fixed = CORE + 16 * (ks[-1] - 4)
    ts = []
    grades = []
    tickets = []
    switch = None
    for i, ((w, kmax, m, b, n, q), k) in enumerate(zip(plan, ks, strict=True)):
        f = (w - 1).bit_length()
        assert k <= kmax and any(
            K == kmax and B == b and M == m and n <= N for K, N, M, B in PAPER
        )
        front = list(frontier(k, b, f, i == 2))
        # The simplified L0 proof trades four list bits for more seed work.
        # Check the combined search tail below, including this larger group.
        limit = 2300000 if plan == SIMPLE and i == 0 else 900000
        if plan in (SPARSE, WIDE, RECOVERED) and i == 0:
            limit = 420000
        fee, work, live, g, cuts = next(p for p in front if p[1] <= limit)
        print(
            "layer",
            i,
            "live",
            live,
            "seed",
            g,
            "cuts",
            cuts,
            "prices",
            work,
            "options",
            [(p[0], p[1]) for p in front[:3]],
        )
        fixed += fee + 16 * (w - int(i == 2)) * q
        layers.append(joint.Layer(n * BLOCK, q, m, b, 0, g, cuts))
        m += f - 4
        t = ticket(n * BLOCK, m, q)
        row = widths(n * BLOCK, m, q, t)
        grades.append(row)
        assert ((33 << 51) * t + 4440) << 139 <= 295 << min(row)
        if i == 0:
            ts.extend((UNIT // g, UNIT // 4))
        else:
            ts[switch], old = UNIT // g, ts[switch]
            ts.append(old)
        ts.extend(UNIT // (c + 2 + (g if j + 1 < f else 0)) for j, c in enumerate(cuts))
        if i < 2:
            switch = len(ts)
            ts.append(UNIT // (q + live[-1]))
        tickets.append(len(ts))
        ts.append(t)
    assert len(ts) == 21
    bits = joint.allocate(ts, swaps=((4, 15),) if tickets[1] == 15 else ())
    group = set(range(13)) - {4} | {tickets[1]}
    for j in tickets:
        while bits[j] < 25:
            donor = max(
                (
                    i
                    for i in range(len(ts))
                    if (i in group) == (j in group)
                    and bits[i] > (25 if i in tickets else 1)
                ),
                key=lambda i: ts[i] << bits[i],
            )
            bits[donor] -= 1
            bits[j] += 1
    if plan in (SPARSE, WIDE, RECOVERED):
        # Reserve another bit for the second ticket after the optional windows.
        assert tickets[1] == 14 and 10 in group
        bits[10] -= 1
        bits[14] += 1
    assert sum(bits[j] for j in group) == 256 and sum(bits) == 384
    exhaustion = sum(
        unfinished([t], (1 << d) - (26 * stopping.WINDOW if j in tickets else 0), True)
        for j, (d, t) in enumerate(zip(bits, ts, strict=True))
    )
    print("nonce", bits, tickets, exhaustion / S, [round(U / t) for t in ts])
    assert exhaustion << 40 < S
    stopping.LAYERS = tuple(layers)
    stopping.TS = ts
    stopping.TICKETS = tuple(tickets)
    opts = {"grades": grades, "fixed_saving": stopping.FIXED - fixed}
    policy = stopping.train(100000, 401, 25, price, 35814, 400, **opts)
    risk = tail(ts)
    limits = []
    for i, (j, (_, _, table)) in enumerate(zip(tickets, policy, strict=True)):
        for limit in range(25, -1, -1):
            rem = 28_300_000 - (limit + 1) * stopping.WINDOW
            term = unfinished(ts[j + 1 :], rem, True) if j + 1 < len(ts) else 0
            if term * (12000 if plan in (SPARSE, WIDE, RECOVERED) else 500) < S:
                break
        risk += term
        limits.append(limit)
        table[: 26 - limit] = False
    print(
        "fixed",
        fixed,
        "exhaustion",
        exhaustion / S,
        "limits",
        limits,
        "risk",
        risk / S,
        flush=True,
    )
    assert 100 * risk < S
    for seed in (571019, 820173):
        _, size, _, work = stopping.evaluate(policy, ns, seed, **opts)
        print(
            seed,
            price,
            ns,
            size.mean(),
            np.quantile(size, 0.99),
            (size < 32768).mean(),
            work.mean(),
            np.quantile(work, 0.99),
            flush=True,
        )


if __name__ == "__main__":
    if sys.argv[1:] == ["--recovered"]:
        run(RECOVERED, 0, 200000)
        sys.exit()
    if sys.argv[1:] == ["--wide"]:
        run(WIDE, 0, 200000)
        sys.exit()
    if sys.argv[1:] == ["--sparse"]:
        run(SPARSE, 0, 200000)
        sys.exit()
    if sys.argv[1:] == ["--core"]:
        run(SIMPLE, 0, 200000)
        sys.exit()
    run(BASE, 0, 200000)
    run(ALT, 0, 100000)
    run(NARROW, 0, 100000)

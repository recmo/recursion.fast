"""Minimum expected wire bytes at each fixed total optional search budget."""
import argparse
from itertools import accumulate
from math import exp, expm1, fsum, log1p
from pathlib import Path

import nine_pmf as m


def layer_costs(hist, probability, unit, steps):
    """Integrate the minimum length CDF with a first-hit fallback if empty."""
    xs, masses = zip(*sorted(hist.items()))
    total = sum(masses)
    terms = [(b-a, mass/total, log1p(-probability*(mass/total)))
             for a, b, mass in zip(xs, xs[1:], accumulate(masses))]
    for j in range(steps+1):
        window = unit*j
        empty = exp(window*log1p(-probability))
        yield xs[-1] - fsum(delta*(-expm1(window*l)+p*empty) for delta,p,l in terms)


def frontier(paths, unit, steps, *, fixed=m.FIXED, tickets=m.TICKETS):
    """Min-plus convolution over all three layers. Trials beyond the windows are extra."""
    if unit <= 0 or steps < 0 or unit*steps+m.BATCH >= 1 << min(m.NONCE_WIDTHS.values()):
        raise ValueError("invalid maximum window")
    rows = [(fixed, ())]
    for hist, ticket in zip(paths, tickets, strict=True):
        costs = list(layer_costs(hist, ticket, unit, steps))
        rows = [min((v+costs[k-j], plan+((k-j)*unit,))
                    for j, (v, plan) in enumerate(rows[:k+1])) for k in range(steps+1)]
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("--unit", type=int, default=25, help="grid spacing in millions")
    p.add_argument("--max", type=int, default=9000, help="maximum window in millions")
    p.add_argument("--stride", type=int, default=500, help="reporting interval in millions")
    args = p.parse_args()
    if args.unit <= 0 or args.stride <= 0 or args.stride % args.unit or args.max % args.unit:
        p.error("positive grid spacing must divide both stride and maximum")
    paths = m.counts(args.cache)
    print("window_M L0_M L1_M L2_M mean_bytes mean_M p95_M p99_M p999_M")
    for n, (mean, plan) in enumerate(frontier(paths, args.unit*10**6, args.max//args.unit)):
        if n*args.unit % args.stride and n*args.unit != args.max:
            continue
        work, _, quant = m.work_law(plan)
        print(n*args.unit, *(v//10**6 for v in plan), round(mean, 5),
              *(round(v/1e6, 3) for v in (work, quant(.95), quant(.99), quant(.999))))

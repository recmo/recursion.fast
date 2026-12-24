"""Model sparse 17/12/9 with integer first-eligible sibling histograms.

Run nice -n 19 python3 -B nine_pmf.py CACHE --unit 25 --overhead 350 375 400.
Use a fresh JSON cache file to regenerate all three PMFs. The time screen
uses local seconds per million trials and agreed final-step projections.
The assumed fixed overhead is a scenario, not an accelerated measurement.
Reported p95 and p99 work are conservative full-window values when a cutoff
is enabled. Optional selection assumes independent uniform oracle answers.
"""
import argparse
import json
from pathlib import Path
from math import exp, expm1, fsum, log1p, log2, prod
from itertools import accumulate

import first_eligible
from merkle_pmf import path_counts
from nine import NEW, SCHEDULE, NONCE_WIDTHS
from windows import BATCH, model

FIXED = 20984-1208
TICKETS = tuple(t/model.DEN for t in NEW)


def counts(destination, *, schedule=SCHEDULE):
    if destination.exists():
        paths = tuple(map(dict, json.loads(destination.read_text())))
    else:
        paths = tuple(path_counts(i,n,q) for i,(n,_,_,q) in enumerate(schedule))
    for i, (h, (n,_,_,q)) in enumerate(zip(paths, schedule, strict=True)):
        if sum(h.values()) != 1 << (40*q) or any(v <= 0 for v in h.values()):
            raise ValueError(f"invalid mass for layer {i}")
        exact = first_eligible.layer(i,n,q)
        if sum(k*v for k,v in h.items()) != exact * (1 << (40*q)):
            raise ValueError(f"invalid first moment for layer {i}")
    if not destination.exists():
        destination.write_text(json.dumps([list(h.items()) for h in paths]))
    return paths


def work_law(budgets, batch=BATCH, tickets=TICKETS):
    """Mean and tail of full optional windows plus first-hit fallback batches."""
    base = sum(budgets)
    logs = [log1p(-t) for t in tickets]
    miss = [exp(batch*x) for x in logs]
    empty = [exp(w*x) for w,x in zip(budgets, logs, strict=True)]
    mean = base+batch*fsum(e/(-expm1(batch*l)) for e,l in zip(empty,logs))
    # Extra batches are zero or an independent geometric shifted to 1.
    # Partial fractions require distinct ticket probabilities.
    coeff = [e*prod(1-empty[j]+empty[j]*(1-s)/(r-s)
                    for j,s in enumerate(miss) if i != j)
             for i,(r,e) in enumerate(zip(miss,empty))]

    def tail(count):
        k = (count-base)//batch
        return 1. if k < 0 else fsum(c*r**k for c,r in zip(coeff,miss))

    def percentile(p):
        lo, hi = -1, 1
        while tail(base+hi*batch) > 1-p:
            hi *= 2
        while hi-lo > 1:
            mid = (lo+hi)//2
            if tail(base+mid*batch) > 1-p:
                lo = mid
            else:
                hi = mid
        return base+hi*batch

    return mean, tail, percentile


def prefix(paths, budgets, *, thresholds=NEW, fixed=FIXED):
    from merkle_pmf import _convolve
    # Round each binary64 mass to a multiple of 2^-80 only for the fast
    # integer convolution. The rounding changes total mass by < 10^-20.
    pair = {}
    a,b = [{x:round(p*(1 << 80)) for x,p in model.best(h,t,w)[0].items()
            if p >= 2**-81} for h,t,w in zip(paths[:2], thresholds, budgets)]
    _convolve(pair, a, b, 1)
    return {fixed+x:p/(1 << 160) for x,p in pair.items()}


def summary(paths, budgets, cutoff=0, *, thresholds=NEW, fixed=FIXED, widths=NONCE_WIDTHS):
    """Strict final-batch stopping threshold. Zero uses full windows."""
    from stopping import Last
    if len(budgets) != 3 or any(w < 0 or w+BATCH >= 1 << bits
            for w,bits in zip(budgets, widths.values(), strict=True)):
        raise ValueError("invalid window or overflow of draw field")
    tickets = tuple(t/model.DEN for t in thresholds)
    pair = prefix(paths,budgets,thresholds=thresholds,fixed=fixed)
    last = Last(paths[2], tickets[2], budgets[2], BATCH)
    entries = [(x,p,last.index(cutoff-1-x)) for x,p in pair.items()]

    def cdf(x):
        return fsum(p*last.cdf(k,last.index(x-s)) for s,p,k in entries)

    def quantile(p):
        lo, hi = min(pair)+last.x[0]-1, max(pair)+last.x[-1]
        while hi-lo > 1:
            mid = (lo+hi)//2
            if cdf(mid) >= p:
                hi = mid
            else:
                lo = mid
        return hi

    if abs(fsum(pair.values())-1.) > 1e-12:
        raise ArithmeticError("prefix PMF did not normalize")
    mean = fsum(p*(x+last.expected_bytes(k)) for x,p,k in entries)
    trials, _, quant = work_law(budgets,tickets=tickets)
    trials += fsum(p*(last.trials[k]-last.trials[0]) for _,p,k in entries)
    return dict(mean=mean, median=quantile(.5), p95=quantile(.95), p99=quantile(.99),
                hit=cdf(model.TARGET-1), trials=trials, upper95=quant(.95), upper99=quant(.99))


RATES = ((.062,.021), (.0533,.035))


def screen(paths, limit, unit=100_000_000):
    """Minimize mean bytes on a grid, screening full-search p99 trials."""
    costs = []
    for h,t in zip(paths,NEW,strict=True):
        total = sum(h.values())
        xs, ws = zip(*sorted(h.items()))
        probs = [c/total for c in accumulate(ws)]
        terms = [(x-y,log1p(-(t/model.DEN)*p),p)
                 for x,y,p in zip(xs[1:],xs,probs)]
        logmiss = log1p(-t/model.DEN)

        def expected(w):
            empty = exp(w*logmiss)
            return xs[-1] - fsum(d*(-expm1(w*l)+empty*p) for d,l,p in terms)

        costs.append([expected(w) for w in range(0,limit+1,unit)])
    best = None
    for i,a in enumerate(costs[0]):
        for j,b in enumerate(costs[1][:len(costs[0])-i]):
            for k in range(len(costs[0])-i-j):
                plan = (i*unit,j*unit,k*unit)
                score = FIXED+a+b+costs[2][k]
                if best is not None and score >= best[0]:
                    continue
                if work_law(plan)[1](limit) <= .01:
                    best = score, plan
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("--overhead", nargs="+", type=float, default=[350.])
    parser.add_argument("--unit", type=int, default=100, help="millions of trials")
    args = parser.parse_args()
    paths = counts(args.cache)
    if args.unit <= 0 or min(args.overhead) < 0:
        parser.error("unit must be positive and overhead nonnegative")
    print("first-eligible draw log2 overflow", [
        (1 << w)*log1p(-t)*log2(exp(1))
        for t,w in zip(TICKETS,NONCE_WIDTHS.values(),strict=True)])
    print("sibling bytes", [sum(k*v for k,v in h.items())/sum(h.values()) for h in paths])
    plans = [((0,0,0),0), ((900_000_000,400_000_000,1_200_000_000),40960)]
    for overhead in args.overhead:
        limit = int(min((20/ratio-overhead)/rate for rate,ratio in RATES)*1e6)
        answer = screen(paths,limit,args.unit*10**6)
        print("screen", overhead, "s local non-search allowance", limit, answer, flush=True)
        if answer:
            plans.extend((answer[1],threshold) for threshold in (0,40000,40960))
    for plan,cutoff in dict.fromkeys(plans):
        row = summary(paths,plan,cutoff)
        print("windows", plan, "cutoff", cutoff, row, flush=True)
        for channel,(rate,ratio) in zip(("timed","secure"),RATES):
            p99 = row["upper99"]*rate/1e6
            print(channel, "mean local search", row["trials"]*rate/1e6,
                  "p99 local search upper", p99, "max local overhead", 20/ratio-p99,
                  "projected p99 at 350s", (350+p99)*ratio, flush=True)


if __name__ == "__main__":
    main()

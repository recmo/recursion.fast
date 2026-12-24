"""Model #1053 secure search and optional last-layer selection on successful draws."""
import argparse
from math import exp, expm1, log1p
from pathlib import Path

from fast_cost import RATE
from first_eligible import layer
from nine_pmf import counts, work_law
from revive import DEN, NEW, SCHEDULE, ticket

BATCH = 1 << 16
P = tuple(t / DEN for t in NEW)
# Estimate nonce work independently by item and byte counts. The earlier
# full stream has identical opening dimensions but a known search budget.
REFERENCE = 7_482_638_336
ITEMS = 383_595_668 - (7_837_629_520 - REFERENCE)
BYTES = (134_866_659_191 - (433_023_653_184 - 40 * REFERENCE)) / 40
FIXED = 18.278139795875177 - ITEMS / RATE


def saving(hist, trials):
    """Mean saving conditional on finding at least one ticket in trials."""
    total = sum(hist.values())
    valid = -expm1(trials * log1p(-P[2]))
    if trials <= 0 or not total:
        raise ValueError("need a positive window and a nonempty histogram")
    if trials == 1:
        return 0.
    acc = 0
    prev = min(hist)
    delta = 0.
    for size, mass in sorted(hist.items()):
        f = acc / total
        best_cdf = -expm1(trials * log1p(-P[2] * f)) / valid
        delta += (size - prev) * (best_cdf - f)
        acc += mass
        prev = size
    return delta


def last_window(hist, budget, reserve=0):
    """Use remaining batches for L2 only, falling back to first hit if empty.

    L0 and L1 use the first eligible draw. The additional search stops
    reserve batches before the modeled deadline. It cannot change which
    draws fit in the constant-throughput model. Real timing can vary.
    """
    if reserve < 0:
        raise ValueError("negative reserve")
    a,b,c = (exp(BATCH * log1p(-p)) for p in P)
    success = gain = 0.
    for k in range(2, budget):
        # Probability that the first two geometric searches use k batches.
        weight = (1-a)*(1-b)*(a**(k-1)-b**(k-1))/(a-b)
        success += weight * (1-c**(budget-k))
        left = budget-k-reserve
        if left > 0:
            gain += weight * (1-c**left) * saving(hist, left * BATCH)
    return success, gain / success if success else 0.


def screen(agreements, draws):
    """Hypothetical repricing only. Assumes unchanged domains and nonce packing."""
    size = 19520
    tickets = []
    for i, ((n,_,_,old),m,q) in enumerate(zip(SCHEDULE,agreements,draws,strict=True)):
        # L0 transmits 192 B. Its remaining 64 B carry displaced path data.
        size += (q-old)*(192,256,240)[i] + layer(i,n,q)
        tickets.append(ticket(i,n,m,q)/DEN)
    mean,_,quantile = work_law((0,0,0),batch=BATCH,tickets=tickets)
    return float(size),mean,FIXED+quantile(.99)/RATE


def main(cache):
    paths = counts(cache, schedule=SCHEDULE)
    base = float(19520 + sum(layer(i,n,q) for i,(n,_,_,q) in enumerate(SCHEDULE)))
    mean,tail,percentile = work_law((0,0,0), batch=BATCH, tickets=P)
    print(f"estimated official search {ITEMS:,} by items, {BYTES:,.0f} by bytes")
    print(f"mean {base:.2f} bytes, {mean:,.0f} trials, {FIXED+mean/RATE:.3f}s secure")
    for p in (.5,.9,.95,.99):
        cost = percentile(p)/RATE
        print(f"p{100*p:g} search {cost:.3f}s, fixed work must fit {20-cost:.3f}s")
    for fixed in (FIXED-2,FIXED-1,FIXED,FIXED+1):
        cap = int((20-fixed)*RATE)//BATCH
        ok,bonus = last_window(paths[2],cap)
        assert abs(ok + tail(cap*BATCH) - 1) < 1e-10
        _,guarded = last_window(paths[2],cap,round(.5*RATE/BATCH))
        print(f"{fixed:.3f}s fixed, {ok:.2%} fit, conditional mean {base-bonus:.2f} B "
              f"or {base-guarded:.2f} B with 0.5s reserve")
    current = [r[1] for r in SCHEDULE]
    for i,(n,m,_,q) in enumerate(SCHEDULE):
        draws = [r[3] for r in SCHEDULE]
        draws[i] -= 1
        delta = base-screen(current, draws)[0]
        trials = DEN/ticket(i,n,m,q-1)
        print(f"L{i} one fewer opening saves {delta:.1f} B, layer search alone {trials/RATE:.1f}s")


    for m,q in [(100069,16),(88000,16),(62000,15)]:
        bounds = (m,12000,1000) if m == 100069 else (m,10500,850)
        size,work,p99 = screen(bounds,(q,11,9))
        print(f"Unproved {bounds} at {q}/11/9: {size:.2f} B, {work:,.0f} trials, "
              f"modeled secure p99 {p99:.3f}s")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path, help="17/11/9 path PMFs, generated if absent")
    main(parser.parse_args().cache)

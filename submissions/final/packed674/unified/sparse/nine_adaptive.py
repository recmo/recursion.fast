"""Model deterministic shared-budget stopping, without changing native code.

The first two layers compare their best eligible sibling size with a table
indexed by *remaining* chunks. A chunk is an integer number of native batches.
The final layer spends all remaining chunks. If a layer exhausts the shared
budget without a ticket, it and all unstarted layers take the first eligible
ticket, including its whole fallback batch in the work count.
"""
from argparse import ArgumentParser
import json
from bisect import bisect_right
from itertools import accumulate
from math import exp, expm1, fsum, log1p
from pathlib import Path

from nine_pmf import BATCH, FIXED, TICKETS, counts, work_law


class Layer:
    def __init__(self, path, ticket, chunk, batch=BATCH):
        self.x, weights = zip(*sorted(path.items()))
        total = sum(weights)
        self.mean = sum(x*p for x,p in path.items())/total
        self.batch = batch
        self.ticket = ticket
        self.wait = batch/(-expm1(batch*log1p(-ticket)))
        self.chunk = chunk
        # A chunk's best eligible sibling length has CDF 1-(1-p*F)^chunk.
        self.cdf = [-expm1(chunk*log1p(-ticket*n/total)) for n in accumulate(weights)]
        self.mass = [b-a for a,b in zip([0.]+self.cdf,self.cdf)]
        self.miss = exp(chunk*log1p(-ticket))

    def solve(self, later, price, forced=None):
        """Bellman recursion for one stage, one pass over cost support per chunk."""
        prev = [x+later[0] for x in self.x]
        first = [self.mean+later[0]+price*self.wait]
        limits = [self.x[-1]]
        for value in later[1:]:
            acc = 0.
            row = []
            cut = -1
            for x, p, f, old in zip(self.x, self.mass, self.cdf, prev):
                # If Y (the new chunk minimum) exceeds the incumbent x,
                # keep x. Otherwise Y becomes the incumbent.
                acc += p*old
                more = acc + (1-f)*old
                stop = x+value
                # The continuation value is increasing and 1-Lipschitz in x
                # by induction, so the stop set is an initial interval.
                if (stop <= more if forced is None else x <= forced[len(first)]):
                    cut = x
                    row.append(stop)
                else:
                    row.append(more)
            limits.append(cut)
            first.append(acc+self.miss*first[-1])
            prev = row
        return first, limits

    def forward(self, incoming, limits):
        """Propagate a CDF of live incumbents and the mass still missing a ticket."""
        out = [0.]*len(limits)
        cdf = [0.]*len(self.x)
        live = 0.
        for j in reversed(range(1,len(limits))):
            live += incoming[j]
            i = bisect_right(self.x,limits[j])
            stopped = cdf[i-1] if i else 0.
            out[j] = stopped
            live -= stopped
            # Among remaining paths min(old,Y) <= x iff old <= x or Y <= x.
            cdf = [(a+(live-a)*g) for a,g in zip(
                (max(0.,v-stopped) for v in cdf),self.cdf)]
        missing = max(0.,live+incoming[0]-cdf[-1])
        out[0] = cdf[-1]
        return out, missing


def native_limits(paths, tickets=TICKETS):
    """Output thresholds depend only on remaining chunks, not the initial cap."""
    layers = [Layer(h,t,128*BATCH) for h,t in zip(paths,tickets,strict=True)]
    _, cuts = optimize(layers, 511, 1000)
    return cuts[:2]


def optimize(layers, chunks, price_per_billion=0., policy=None, *, fixed=FIXED):
    """Minimize expected bytes plus price times expected overrun, in billions."""
    price = price_per_billion/1e9
    costs = [0.]*(chunks+1)
    cuts = []
    for i in reversed(range(len(layers))):
        forced = None if policy is None else policy[i]
        costs, limits = layers[i].solve(costs,price,forced)
        cuts.insert(0,limits)
    # There is no later stage to fund, so spend the entire tail even on ties.
    cuts[-1] = [layers[-1].x[-1]]+[-1]*chunks
    incoming = [0.]*chunks+[1.]
    missing = []
    for layer, limits in zip(layers,cuts,strict=True):
        incoming, miss = layer.forward(incoming,limits)
        missing.append(miss)
    if abs(fsum(missing)+incoming[0]-1.) > 1e-9:
        raise ArithmeticError("lost stopping probability")
    batch = layers[0].batch
    laws = [work_law((0,)*(len(layers)-i),batch=batch,tickets=[l.ticket for l in layers[i:]])
            for i in range(len(layers))]
    extra = fsum(m*law[0] for law,m in zip(laws,missing))

    def tail(batches):
        return fsum(m*law[1](batches*batch) for law,m in zip(laws,missing))

    base = chunks*layers[0].chunk

    def quant(p):
        lo, hi = -1, 1
        while tail(hi) > 1-p:
            hi *= 2
        while hi-lo>1:
            mid = (lo+hi)//2
            if tail(mid) > 1-p:
                lo = mid
            else:
                hi = mid
        return base+hi*batch

    return dict(mean=costs[-1]-price*extra+fixed, trials=base+extra, base=base,
                missing=missing, p95=quant(.95), p99=quant(.99), p999=quant(.999)),cuts


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('cache', type=Path)
    parser.add_argument('--emit',type=Path,help="write the fixed 128-batch, price-1000 table")
    parser.add_argument('--batch-count',type=int,default=128)
    parser.add_argument('--millions',type=int,nargs='+',default=[7500,8000,8500,9000])
    parser.add_argument('--prices',type=float,nargs='+',default=[1000.])
    parser.add_argument('--eleven',action='store_true')
    args = parser.parse_args()
    if args.eleven:
        import eleven_domain as spec
        paths = counts(args.cache,schedule=spec.SCHEDULE)
        tickets = tuple(t/(1<<64) for t in spec.NEW)
        fixed = 19520
    else:
        paths, tickets, fixed = counts(args.cache), TICKETS, FIXED
    if args.emit:
        args.emit.write_text(json.dumps(native_limits(paths,tickets))+"\n")
        return
    from static_frontier import frontier
    chunk = BATCH*args.batch_count
    baseline = frontier(paths, chunk, max(args.millions)*10**6//chunk,
                        tickets=tickets, fixed=fixed)
    layers = [Layer(h,t,chunk) for h,t in zip(paths,tickets)]
    for m in args.millions:
        print("static",m,baseline[m*10**6//chunk],flush=True)
        for price in args.prices:
            row,cuts = optimize(layers,m*10**6//chunk,price,fixed=fixed)
            print(m,price,row,flush=True)
            print([[c[j] for j in [1,2,4,8,16,32,64,128,len(c)-1] if j<len(c)]
                   for c in cuts[:2]],flush=True)


if __name__ == '__main__':
    main()

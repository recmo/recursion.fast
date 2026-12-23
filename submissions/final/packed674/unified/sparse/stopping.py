"""Evaluate the native final-batch cutoff, partial windows and first-ticket fallback.

Integer histograms are converted to binary64 probabilities. Trial counts
include every draw query in a fallback batch.
"""
import argparse
from bisect import bisect_right
from collections import defaultdict
from itertools import accumulate
from math import exp, expm1, fsum, log1p
import windows as w


class Last:
    def __init__(self, counts, ticket, budget, batch):
        self.x, weights = zip(*sorted(counts.items()))
        total = sum(weights)
        f = self.f = [0.] + [n/total for n in accumulate(weights)]
        whole, last = divmod(budget, batch)
        self.empty = exp(budget * log1p(-ticket))
        logs = [log1p(-ticket*p) for p in f]
        self.batch_hit = [-expm1(batch*l) for l in logs]
        self.last_hit = [-expm1(last*l) for l in logs]
        self.full = [-expm1(budget*l) + self.empty*p for l,p in zip(logs,f)]
        self.reach = [exp(whole*batch*l) for l in logs]
        self.mult = [-expm1(whole*batch*l)/q if q else float(whole)
                     for l,q in zip(logs,self.batch_hit)]
        self.trials = [batch*g + last*r + self.empty*batch/self.batch_hit[-1]
                       for g,r in zip(self.mult,self.reach)]
        self.means = [self.mean(c) for c in (self.full, self.batch_hit, self.last_hit, f)]

    def mean(self, cdf):
        return list(accumulate((x*(b-a) for x,a,b in zip(self.x,cdf,cdf[1:])), initial=0.))

    def index(self, limit):
        return bisect_right(self.x, limit)

    def cdf(self, k, j):
        # At or above the cutoff the full search has the same CDF.
        # Below it all earlier batches must have missed the cutoff.
        if j >= k:
            return self.full[j]
        return self.mult[k]*self.batch_hit[j] + self.reach[k]*self.last_hit[j] + self.empty*self.f[j]

    def expected_bytes(self, k):
        a,b,c,d = self.means
        return a[-1]-a[k] + self.mult[k]*b[k] + self.reach[k]*c[k] + self.empty*d[k]


def prefix_counts(paths, budgets):
    a,b = (w.model.best(h, t, n)[0] for h,t,n in zip(paths[:2], w.TICKETS, budgets))
    pair = defaultdict(float)
    for x,p in a.items():
        for y,q in b.items():
            pair[w.FIXED+x+y] += p*q
    return pair


def summary(paths, budgets, target=w.model.TARGET, *, pair=None):
    if pair is None:
        pair = prefix_counts(paths, budgets)
    last = Last(paths[2], w.TICKETS[2]/w.model.DEN, budgets[2], w.BATCH)
    entries = [(x,p,last.index(target-1-x)) for x,p in pair.items()]

    def below_or_equal(y):
        return fsum(p * last.cdf(k, last.index(y-x)) for x,p,k in entries)

    def quantile(level):
        low, high = min(pair)+last.x[0], max(pair)+last.x[-1]
        while low < high:
            mid = (low+high)//2
            if below_or_equal(mid) >= level:
                high = mid
            else:
                low = mid+1
        return high

    mean = fsum(p*(x+last.expected_bytes(k)) for x,p,k in entries)
    _, trials, upper95, upper99 = w.work(budgets)
    trials += fsum(p*(last.trials[k]-last.trials[0]) for _,p,k in entries)
    return dict(mean=mean, median=quantile(.5), p95=quantile(.95), p99=quantile(.99),
                below_40k=below_or_equal(w.model.TARGET-1), trials=trials,
                full_work_p95=upper95, full_work_p99=upper99)


def self_test():
    from itertools import product
    # Each trial can miss or yield one of three costs with equal probability.
    for budget in range(7):
        model = Last({1:1, 4:1, 9:1}, .75, budget, 2)
        for k,cutoff in enumerate((0,1,4,9)):
            mass = defaultdict(float)
            trials = 0.
            for samples in product((1,4,9,99), repeat=budget):
                prob = 4.**-budget
                best = 99
                for i in range(0,budget,2):
                    batch = samples[i:i+2]
                    trials += len(batch)*prob
                    best = min(best,min(batch))
                    if best <= cutoff:
                        break
                if best == 99:
                    for x in model.x:
                        mass[x] += prob/3
                    trials += prob*2/(1-.25**2)
                else:
                    mass[best] += prob
            for j,x in enumerate(model.x,1):
                assert abs(model.cdf(k,j)-sum(p for a,p in mass.items() if a<=x)) < 1e-10
            assert abs(model.expected_bytes(k)-sum(a*p for a,p in mass.items())) < 1e-10
            assert abs(model.trials[k]-trials) < 1e-10


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test-only", action="store_true")
    parser.add_argument("--all", action="store_true", help="compare all native window forecasts")
    parser.add_argument("--cutoffs", type=int, nargs="+", default=[w.model.TARGET],
                        help="strict final byte thresholds, use 0 for full windows")
    args = parser.parse_args()
    self_test()
    if not args.test_only:
        from merkle_pmf import sparse_counts
        paths = sparse_counts()
        for plan in w.WINDOWS if args.all else [(900,400,1200)]:
            budgets = tuple(n*1_000_000 for n in plan)
            pair = prefix_counts(paths, budgets)
            for cutoff in args.cutoffs:
                print(plan, cutoff, summary(paths, budgets, cutoff, pair=pair), flush=True)

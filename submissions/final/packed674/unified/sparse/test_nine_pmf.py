"""Small exact checks and optional cached production checks for nine_pmf."""
from itertools import product
from math import fsum, prod
import os
from pathlib import Path
import unittest

import nine_pmf as m


class Nine(unittest.TestCase):
    def test_static_frontier(self):
        from static_frontier import frontier
        paths = [{2:3, 5:2}, {1:3, 7:4}, {0:2, 23:3}]
        unit = 100_000_000
        for n, (mean, plan) in enumerate(frontier(paths, unit, 12)):
            self.assertEqual(sum(plan), n*unit)
            def cost(budgets):
                return m.FIXED + fsum(x*p for h,t,b in zip(paths,m.NEW,budgets)
                                      for x,p in m.model.best(h,t,b)[0].items())
            self.assertAlmostEqual(mean, cost(plan))
            self.assertAlmostEqual(mean, min(cost((i*unit, j*unit, (n-i-j)*unit))
                                             for i in range(n+1) for j in range(n-i+1)))
        with self.assertRaises(ValueError):
            frontier(paths, 2**34, 1)

    def test_work(self):
        for plan in ((0,0,0),(0,1,3),(2,3,7)):
            rates = (.125,.25,.5)
            batch = 2
            mean, tail, quant = m.work_law(plan,batch,rates)
            # Directly enumerate all triples of fallback batch counts.
            def mass(w,p,n):
                empty = (1-p)**w
                r = (1-p)**batch
                return 1-empty if n == 0 else empty*(1-r)*r**(n-1)
            for k in range(10):
                prob = fsum(prod(mass(w,p,n) for w,p,n in zip(plan,rates,ns))
                            for ns in product(range(k+1),repeat=3) if sum(ns) <= k)
                self.assertAlmostEqual(tail(sum(plan)+k*batch), 1-prob)
            self.assertAlmostEqual(mean, fsum(tail(i) for i in range(1000)))
            for p in (.95,.99):
                self.assertGreater(tail(quant(p)-1), 1-p)
                self.assertLessEqual(tail(quant(p)), 1-p)

    def test_sizes(self):
        paths = [{0:3,2:2}, {0:3,7:4}, {0:2,23:3}]
        for plan in [(0,0,0), (850000000,400000000,2174000000)]:
            laws = [m.model.best(h,t,w)[0] for h,t,w in zip(paths,m.NEW,plan)]
            cases = sorted((m.FIXED+sum(xs),prod(h[x] for h,x in zip(laws,xs)))
                           for xs in product(*laws))
            ans = m.summary(paths,plan)
            self.assertAlmostEqual(ans["mean"], fsum(x*p for x,p in cases))
            for k,p in [("median",.5),("p95",.95),("p99",.99)]:
                self.assertEqual(ans[k], next(x for x,_ in cases
                                 if fsum(q for y,q in cases if y<=x) >= p))
            self.assertAlmostEqual(ans["hit"],1.)

    def test_cutoff(self):
        paths = [{9000:1}, {6000:1}, {5000:1,6100:1,6500:1}]
        plan = (0,0,3000000001)
        full = m.summary(paths,plan)
        early = m.summary(paths,plan,40960)
        self.assertAlmostEqual(full['hit'],early['hit'])
        self.assertGreater(early['mean'],full['mean'])
        self.assertLess(early['trials'],full['trials'])
        with self.assertRaises(ValueError):
            m.summary(paths,(0,1<<34,0))

    def test_grid(self):
        paths = [{1:1,3:2}, {1:2,15:3}, {2:1,17:3}]
        limit, unit = 3500000000, 500000000
        best = min((m.summary(paths,plan)['mean'],plan)
                   for plan in product(range(0,limit+1,unit),repeat=3)
                   if m.work_law(plan)[2](.99) <= limit)
        found = m.screen(paths,limit,unit)
        self.assertAlmostEqual(best[0], found[0])
        self.assertEqual(best[1],found[1])

    @unittest.skipUnless(os.getenv('NINE_PMF'), 'set NINE_PMF to production cache path')
    def test_production(self):
        paths = m.counts(Path(os.environ['NINE_PMF']))
        first = m.summary(paths,(0,0,0))
        self.assertAlmostEqual(first["mean"],40435.83968942867)
        self.assertEqual([first[k] for k in ('median','p95','p99')],[40441,40809,40905])
        self.assertEqual(first["upper99"],2677014528)
        self.assertAlmostEqual(first['hit'], .9945934091212776)


if __name__ == '__main__':
    unittest.main()

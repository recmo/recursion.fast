import unittest
from types import SimpleNamespace

from canopy import BATCH, DEN, SCHEDULE, Model, control, pages, path, sweep, ticket
from first_eligible import expected
from nine_pmf import work_law


class CanopyTest(unittest.TestCase):
    def test_control(self):
        size, _, p95, mean = control((17,11,9))
        self.assertAlmostEqual(size, 40134.213317, places=5)
        probs = [ticket(i,n,m,q)/DEN for i,(n,m,_,q) in enumerate(SCHEDULE)]
        ref, _, quantile = work_law((0,0,0), batch=BATCH, tickets=probs)
        self.assertEqual(p95, quantile(.95))
        self.assertAlmostEqual(mean, ref)
        self.assertLess(control((18,12,10))[2], control((18,12,9))[2])

    def test_paths(self):
        for d in (0, 7, 18, 23):
            self.assertAlmostEqual(path(23,18,d,False).wire,
                                   float(expected(1<<23,18,[0]*(23-d)+[32]*d)))
        self.assertEqual(path(22,27,16,True).trace, 36288)
        self.assertEqual(pages(278999), 192)
        self.assertEqual(pages(278999-36288), 182)

    def test_nested(self):
        for kind in ('WHIR','BEEP'):
            forced = Model(kind,False,force=1).cuts(23,18,2)
            self.assertTrue(forced)
            self.assertTrue(all(c.plan.count('C') >= 2 for c in forced))
            opt = Model(kind,False).cuts(23,18,2)
            self.assertLess(min(c.wire for c in opt), min(c.wire for c in forced))

    def test_grid(self):
        args = SimpleNamespace(bits=134,max_log=23,depth=2,force=False,
                               us=5,extra_ms=0,extra_s=0,extra_pages=0)
        rows = list(sweep(args))
        self.assertEqual({r['config'] for r in rows}, {'control','inner','L0','both'})
        best = min((r for r in rows if r['fit']), key=lambda r:r['size'])
        self.assertEqual((best['config'],best['schedule'],best['size']),
                         ('control','18/12/9',41678.33))


if __name__ == '__main__':
    unittest.main()

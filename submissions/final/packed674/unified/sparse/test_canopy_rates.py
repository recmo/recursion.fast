import unittest
from canopy import RATE, control
from canopy_batch import residual
from canopy_rates import terminal, intermediate, p95


class RateTests(unittest.TestCase):
    def test_control(self):
        for qs in [(17,11,9),(18,12,10)]:
            opts = [next(x for x in terminal(i,[],.5,0)
                         if x.name == f'{g}/{q}')
                    for i,(g,q) in enumerate(zip((32,32,12),qs))]
            size,_,quantile,_ = control(qs)
            self.assertAlmostEqual(40134.213317069414+sum(o.size for o in opts),size)
            self.assertAlmostEqual(p95(tuple(o.prob for o in opts)),quantile/RATE)
            self.assertEqual(sum(o.seconds for o in opts),0)
        for i,name in enumerate(('22/27','20/20')):
            x = next(o for o in intermediate(i,[],.5,.5) if o.name==name)
            self.assertEqual((x.size,x.seconds),(0,0))

    def test_sharing(self):
        for i,left,right in [(0,'28/18','32/11'),(3,'20/36','22/17')]:
            separate,fused = [residual(i,left,right,s)[0] for s in (0,1)]
            self.assertLess(fused,0)
            self.assertGreater(separate,0)
            cross = separate/(separate-fused)
            self.assertAlmostEqual(residual(i,left,right,cross)[0],0)
            if i==0:
                self.assertAlmostEqual(cross,.79384348,places=7)

    def test_redistribution(self):
        a,b = [next(o for o in terminal(i,[],.5,0) if o.name==name)
               for i,name in [(0,'28/18'),(2,'14/9')]]
        self.assertLess(a.seconds,0)
        self.assertGreater(b.seconds,0)
        self.assertLess(a.seconds+b.seconds,0)


if __name__ == '__main__':
    unittest.main()

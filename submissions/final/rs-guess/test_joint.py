"""Small exact checks for joint.py. Run with python3 -B -m unittest test_joint."""
import unittest
from itertools import product
from fractions import Fraction as F
import joint as j
from opening_cost import siblings


def exhaustive(i,n,q,scale):
    h=(n-1).bit_length()
    deep=2*n-2**h
    total=0
    for draws in product(range(scale),repeat=q):
        positions=[x*n//scale for x in draws]
        live={2**h+p if p<deep else n+p-deep for p in positions}
        for depth in reversed(range(1,h+1)):
            now={x for x in live if x>=2**depth}
            total+=sum((x^1) not in now for x in now)*j.width(i,h-depth)
            live=(live-now)|{x//2 for x in now}
    return F(total,scale**q)


class ModelTests(unittest.TestCase):
    def test_ragged(self):
        for i,n,q in product(range(3),range(2,12),range(1,4)):
            self.assertEqual(j.paths(i,n,q,13),exhaustive(i,n,q,13))

    def test_power_two(self):
        for q in (1,2,16,17):
            self.assertEqual(j.paths(0,2**23,q),siblings(q))

    def test_baseline(self):
        self.assertEqual([j.ticket(*l[:3],l.slack) for l in j.BASE],
                         [267764471396,917411716447,1053867546472])
        size,n,trials,var,miss,bits=j.Model(j.BASE).metrics()
        self.assertEqual(n,19922944)
        self.assertEqual(sum(bits),384)
        self.assertEqual(sum(bits[:13])-bits[4]+bits[14],256)
        self.assertLess(miss,2**-40)
        self.assertEqual(round(trials),106559627)

    def test_replay_budget(self):
        self.assertEqual(j.replay_budget([j.U]*3),3)
        for t in (j.U//2,j.U//1000,1):
            # For two equal tickets the exact tail after n draws is the
            # probability of zero or one successes.
            from math import exp, log1p
            p = t/j.U
            n = j.replay_budget([t,t])
            self.assertLessEqual(exp(n*log1p(-p))*(1+n*p/(1-p)),.01)
            self.assertLess(n,11/p)
            self.assertLess(j.replay_budget([t]),n)
            self.assertGreater(j.replay_budget([t,t],.001),n)

    def test_timed(self):
        (score,model), = j.search([],timed=True)
        self.assertEqual(model.layers,j.BASE)
        self.assertAlmostEqual(score[1],sum(l.n*w for l,w in zip(j.BASE,j.COMMIT)))
        self.assertEqual(score[3],j.replay_budget(j.wire_thresholds(j.BASE)))

    def test_wire(self):
        ts = j.wire_thresholds(j.BASE)
        self.assertEqual([ts[k] for k in (0,1,6,8,13,15)],
                         [j.UNIT//x for x in (6889,4,128,25,11,20)])
        self.assertEqual([ts[k] for k in (7,14,20)],
                         [j.ticket(*l[:3],l.slack) for l in j.BASE])

    def test_extra_initial_samples(self):
        for k,b,gain in zip(j.K,(77,77,76),(37,39,40),strict=True):
            seed,cuts = j.probes(k,b)
            old = j.reserve(k,b,seed,cuts)
            self.assertLessEqual(old,1)
            self.assertLessEqual(j.reserve(k,b+gain,seed,cuts,1),old)
            self.assertGreater(j.reserve(k,b+gain+1,seed,cuts,1),1)
        ts = j.wire_thresholds(j.BASE,(1,1,1))
        self.assertEqual((ts[8],ts[15]),(j.UNIT//26,j.UNIT//21))
        original = j.wire_thresholds(j.BASE)
        self.assertEqual([i for i in range(21) if ts[i]!=original[i]], [8,15])

    def test_candidate(self):
        covers = [dict(layer=i,n=n,m=m,bits=b) for i,(n,m,b) in enumerate(
            [(15204352,112000,77),(3801088,8100,77),(2752512,750,76)])]
        models = j.search(covers)
        _, best = min((x for x in models if x[0][2] < 11500000),key=lambda row: row[0][0])
        size,n,trials,var,miss,bits = best.metrics()
        self.assertEqual(tuple(l.draws for l in best.layers),(15,12,9))
        self.assertEqual(round(size,0),39027)
        self.assertEqual(n,21757952)
        self.assertLess(trials,11500000)
        self.assertLess(miss,2**-40)
        for i,l in enumerate(best.layers):
            self.assertLessEqual(j.charge(i,l.agreement,l.draws),1841)
            t = l.thresholds(i)[-1]
            self.assertLessEqual(33*2**51*t+4440,54*2**93)
            a = (l.agreement+20)*(-(-j.R//l.n))
            self.assertLessEqual(t*a**l.draws*2**139,1895*2**(64+40*l.draws))

    def test_probes(self):
        for k,b,g,c,expected in [(32774,75,33597,(40837,40583,40331,40079),.9999644),
                                 (2052,77,1666,(1799,1894,1994,2099),.9994850),
                                 (132,76,33,(16,23,32,46),.9513968)]:
            self.assertAlmostEqual(float(j.reserve(k,b,g,c)),expected,places=7)
        for k,l in zip(j.K,j.BASE):
            g,c=j.probes(k,l.bits)
            self.assertLessEqual(j.reserve(k,l.bits,g,c),1)
            for i,a in enumerate(c):
                if a>1:
                    self.assertGreater(j.reserve(k,l.bits,g,c[:i]+(a-1,)+c[i+1:]),1)


class GradeTests(unittest.TestCase):
    def test_schedule(self):
        import grades as g
        for row,(lo,hi) in zip(g.BYTES,[(7,14),(4,11),(1,8)],strict=True):
            self.assertEqual(row,(29,)*lo+(30,)*(hi-lo)+(31,)*(len(row)-hi))
        for bank in (1841,1583,1600):
            for row,(n,q,a,t) in zip(g.schedule(bank),g.LAYOUT,strict=True):
                self.assertEqual(len(row),(n-1).bit_length())
                for r,b in enumerate(row):
                    def fits(bits):
                        return ((1895<<238)*((a+(1<<r))**q-a**q) <= (bank<<bits)*a**q
                                and ((33<<51)*t+4440)<<139 <= (1895-bank)<<bits)
                    self.assertTrue(b==248 or fits(b))
                    self.assertFalse(fits(b-1))

    def test_savings(self):
        import grades as g
        saving = 0
        for i,(n,q,_,_) in enumerate(g.LAYOUT):
            counts = j.paths(i,n,q,counts=True)
            saving += j.paths(i,n,q)-sum(x*y for x,y in zip(counts,g.BYTES[i],strict=True))
        self.assertAlmostEqual(float(saving),380.61380171)


class StoppingTests(unittest.TestCase):
    def test_exact_costs(self):
        import stopping as s
        import numpy as np
        rng = np.random.default_rng(128)
        for i,l in enumerate(s.LAYERS):
            h = (l.n-1).bit_length()
            deep = 2*l.n-2**h
            positions = rng.integers(l.n,size=(256,l.draws))
            positions[:4] = np.array([0,deep-1,deep,l.n-1])[:,None]
            positions[4:8,:4] = [deep,deep-1,0,0]
            import grades as g
            actual = s.costs(i,positions)
            graded = s.costs(i,positions,grades=g.BYTE_BITS)
            packed = s.costs(i,positions,grades=g.BITS)
            for x,y,z,row in zip(actual,graded,packed,positions,strict=True):
                live = {int(2**h+p if p<deep else l.n+p-deep) for p in row}
                size = new_size = bits = 0
                while max(live)>1:
                    node = max(live)
                    live.remove(node)
                    if node^1 in live:
                        live.remove(node^1)
                    else:
                        r = h+1-node.bit_length()
                        size += j.width(i,r)
                        new_size += g.BYTES[i][r]
                        bits += g.BITS[i][r]
                    live.add(node//2)
                self.assertEqual(x,size)
                self.assertEqual(y,new_size)
                self.assertEqual(z,(bits+7)//8)

    def test_recovery_target_and_pairing(self):
        import stopping as s
        import numpy as np
        policy = s.train(500,98,5,3,38500,200,recover=True)
        shifted = s.train(500,98,5,3,38612,200)
        for (_,_,a),(_,_,b) in zip(policy,shifted):
            np.testing.assert_array_equal(a,b)
        first = s.train(500,98,0,3,38500,200)
        a,b,c,d = s.evaluate(policy,1000,99,recover=True)
        x,_,y,_ = s.evaluate(first,1000,99)
        np.testing.assert_array_equal(x,a+112)
        np.testing.assert_array_equal(y,c)
        self.assertTrue(np.any(d>c))
        self.assertTrue(np.any(a>b))

    def test_stop(self):
        import stopping as s
        import numpy as np
        for windows in (0,5):
            policy = s.train(500,98,windows,3,38500,200)
            a,b,c,d = s.evaluate(policy,1000,99)
            self.assertTrue(np.all(a>=b))
            self.assertTrue(np.all(d>=c))
            self.assertTrue(np.all((d-c)%s.WINDOW==0))
            self.assertTrue(np.all(d-c<=windows*s.WINDOW))
            if not windows:
                self.assertTrue(np.array_equal(a,b))
            else:
                self.assertTrue(np.any(a>b))


if __name__=='__main__':
    unittest.main()

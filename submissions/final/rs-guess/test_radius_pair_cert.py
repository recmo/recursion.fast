"""Cross-check the auxiliary protocol generation on a small exact mask."""
from fractions import Fraction
import unittest

from radius_arithmetic import U, log
from radius_pair_cert import ticket
from radius_shortening import Paths
from radius_scaled_kernel import routes_module


class PairCertificates(unittest.TestCase):
    def test_mask_price(self):
        gen = Paths(10,30,[])
        for f in (2,7):
            t = 8
            r = min(Fraction(3,4),Fraction(f,t))
            q = Fraction(19*t*gen.m,100*1000)
            odds = r/(1-r)
            mass = sum(i*odds**2*(1+odds)**(t-1-i) for i in range(t))
            ratio = q*odds**2/((1-q)*mass)
            expected = 64*U+log(ratio.numerator,ratio.denominator)
            def terms(w):
                return ticket(gen,1000,U//2,f,(t,w,1,1,2,-100))
            self.assertEqual(terms(1),terms(5))
            self.assertEqual(int(terms(1).split("⟩,")[1].split(",")[5]),expected)

    def test_crossings(self):
        def row(c,b):
            return 80,c,b,(1,0,0,0),10,30,1000,1,[]
        a,b = row(2,7),row(7,0)
        code = routes_module([a,b])
        self.assertIn("Route tab80 10 30 1000 80 2 books0",code)
        for incomplete in ([a],[b],[a,row(6,0)]):
            with self.assertRaises(AssertionError):
                routes_module(incomplete)

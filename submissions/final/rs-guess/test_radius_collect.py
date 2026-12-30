"""Directed coefficient and logarithm checks for both main layers."""
from fractions import Fraction as Q
import unittest

from radius_arithmetic import U, log
from radius_collect import P, centered
from radius_log_table import S, upper


class Coefficients(unittest.TestCase):
    def test_centering(self):
        for k,m,e in ((24838,67200,50),(1556,5880,71)):
            a = Q(k,m)
            eta = Q(e,500)
            for d in (-100,0,30000,1999999):
                c,b,h = -10000,23456,12345
                if d<0:
                    x,y,w = Q(c,P),Q(b,100000),Q(h,100000)
                elif d==0:
                    x,y,w = 0,a,0
                else:
                    width = Q(d,P)
                    x = a/2-width/4-a*a/(4*width)
                    y = Q(1,2)+(2*a-eta)/(4*width)
                    w = (1-eta)/(4*width)
                for z in (0,1,P//3,P):
                    C,B,H,L = centered(d,z,c,b,h,k,m,e)
                    self.assertGreater(L,0)
                    self.assertEqual(Q(C,L),x+w*Q(z,P)**2)
                    self.assertEqual(Q(B,L),y-2*w*Q(z,P))
                    self.assertEqual(Q(H,L),w)

    def test_log_boundaries(self):
        for k in (0,1,16,63,64,127):
            self.assertEqual(upper(k*U),S**3<<k)
        for a,b in ((1,10**15),(10**15,1),(3,7),(7,3),(10**8-1,10**8)):
            p = 64*U+log(a,b)
            self.assertLessEqual(upper(p)*b,(a<<64)*S**3)
            self.assertGreater(upper(p+1)*b,(a<<64)*S**3)

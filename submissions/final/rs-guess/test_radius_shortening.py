"""Cross-check the shortening witness against the unscaled credit formula."""
from math import comb, log2
import unittest

from radius_arithmetic import U, log
from radius_shortening import Generator, path


class ShorteningTest(unittest.TestCase):
    def test_full_path(self):
        gen = Generator(1)
        k = gen.k
        r = 10000
        inv = log(10**8-r,r)+64*U
        t = U//2
        loss = 3
        beta,name = gen.witness(t,inv,loss,10*U)
        end = gen.m-k
        stop,steps = path(k,end,gen.cases,t,inv,loss,beta)
        self.assertGreater(len(steps),1)
        self.assertLessEqual(beta*stop/U,log2(comb(k+stop,k))+loss)
        for i,v in steps:
            g,j,bits = gen.cases[i]
            self.assertEqual(stop,g)
            self.assertGreater(v,g)
            h = k-j/2
            for x in (g,(g+v)//2,v):
                left = log2(comb(k+x,k))-555+k*log2(k/h)
                right = (log2(comb(k+x,k-j))-bits+j*log2((10**8-r)/r)
                         +(k-j)*log2((k-j)/h))
                self.assertLessEqual(beta*x/U,(left+right)/2+loss)
            stop = v
        self.assertEqual(stop,end)
        self.assertEqual((beta,name),gen.witness(t,inv,loss,10*U))
        self.assertEqual(len(gen.paths),1)

    def test_cap_allows_ordinary_only(self):
        gen = Generator(1)
        beta,_ = gen.witness(U//2,70*U,0,U)
        self.assertEqual(beta,U)
        self.assertEqual(gen.lengths,[1])

    def test_no_available_row(self):
        with self.assertRaisesRegex(ValueError,"uncovered"):
            path(10,20,[(20,5,1)],U//2,64*U,0,10*U)

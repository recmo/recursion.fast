"""Check the common polynomial chord directly against exact probabilities."""
from fractions import Fraction as Q
import unittest

from radius_scaled import M, endpoint, errors


def exact(t,y):
    # Directly sum all two-hit probabilities. No geometric closed forms.
    def hit(i):
        if i<2:
            return 0
        return 1-(1-y)**i-i*y*(1-y)**(i-1)
    return hit(t), y*sum(hit(i) for i in range(t)), y*hit(t)


class Scaled(unittest.TestCase):
    def test_strict_chord(self):
        from radius_scaled import strict_chord
        # The minimum of a + (b-a-w)t + w*t² is at a clamped vertex
        # for w > 0, and otherwise at an endpoint.
        for a in range(-1,8):
            for b in range(-1,8):
                for w in range(-2,33):
                    low = min(a,b)
                    if w > 0:
                        t = min(1,max(0,Q(a+w-b,2*w)))
                        low = a+(b-a-w)*t+w*t*t
                    self.assertEqual(strict_chord(a,b,w),low>0)

    def test_adaptive_cover(self):
        from radius_scaled import intervals
        def passes(l,h):
            return (h-l == 1 or 3 <= h-l <= 5+l//4) and h <= 257
        end = 0
        for l,h in intervals(passes,257):
            self.assertEqual(l,end)
            self.assertTrue(passes(l,h))
            end = h
        self.assertEqual(end,257)
        with self.assertRaises(ValueError):
            list(intervals(lambda l,h: False,3))

    def test_endpoints(self):
        for t in (0,1,2,3,7,31):
            for z in (0,1,M//4096,M//3,M-1,M):
                h,d,_=exact(t,Q(z,M))
                prev=exact(max(0,t-1),Q(z,M))[0]
                g=endpoint(t,z)
                self.assertLessEqual(g.hit,h*M**3)
                self.assertLessEqual(h*M**3,g.upper_hit)
                self.assertLessEqual(g.marks,d*M**3)
                self.assertLessEqual(d*M**3,g.upper_marks)
                self.assertLessEqual(prev*M**3,g.prior_hit)

    def test_signed_chord(self):
        negative=False
        for t in (0,1,2,3,7,31):
            for l,h in ((0,1),(0,M),(0,M//4096),(M//10,M//7),(M//3,M),(M-1,M)):
                a,b=exact(t,Q(l,M)),exact(t,Q(h,M))
                g=errors(t,l,h)
                negative |= min(g)<0
                for theta in (Q(0),Q(1,9),Q(1,2),Q(5,7),Q(1)):
                    y=((1-theta)*l+theta*h)/M
                    diff=[(1-theta)*v+theta*w-f for v,w,f in zip(a,b,exact(t,y),strict=True)]
                    u=theta*(1-theta)
                    self.assertLessEqual(diff[0]*M**3,u*g.hit)
                    self.assertLessEqual(diff[1]*M**3,u*g.marks)
                    self.assertLessEqual(-diff[1]*M**3,u*g.neg_marks)
                    self.assertLessEqual(diff[2]*M**4,u*g.weighted)
                    self.assertLessEqual(-diff[2]*M**4,u*g.neg_weighted)
        self.assertTrue(negative)

    def test_collected_sign(self):
        self.check_collected(False)
        self.check_collected(True)

    def check_collected(self,interpolate):
        # Bound G at interior points without using the collected coefficients.
        from radius_scaled import S, comparison, ranges, crossing_weight
        c,b=3,6
        m,n=13,71
        p,H,B=17,5,11
        cash=-17*M*S**2
        for trials in ([],[(3,5,7,23)],[(6,1,2,3),(10,4,8,7)]):
            for l,h in ((0,M//3),(M//10,M//7),(M//2,M)):
                (s,e),late=ranges(c,b,trials,l,h,80,interpolate)
                for price in (-19,13):
                    left,right,W=comparison(c,b,cash,trials,(p,price,H,B),m,n,80,l,h,interpolate)
                    for theta in (Q(0),Q(1,3),Q(1)):
                        y=((1-theta)*l+theta*h)/M
                        _,tc,yc=exact(c,y)
                        _,tb,yb=exact(b,y)
                        value=cash*y/M+S**2*(p*(Q(m,n)-y)+price*y*y+H*yc-B*yb)
                        for (t,r,v,j),u in zip(trials,late,strict=True):
                            ht,tt,_=exact(t,y)
                            early=c*(s*yc-e*y/M)-s*tc
                            after=S*tc if t==c else (
                                S*(tb-(b-c-1)*yb)+u*(tt-tb-(t-b)*yb))
                            if interpolate and t>=b:
                                after=S*tc+crossing_weight(c,b)*yc+u*(tt-tb-(t-b)*yb)
                            value+=S*(r*ht+v*tt)+j*(early+after)
                        lower=(1-theta)*left+theta*right-theta*(1-theta)*W
                        self.assertLessEqual(lower,M**4*value)

    def test_pair_chord(self):
        from radius_scaled import S, crossing_weight
        sites=[Q(0),Q(1,9),Q(1,3),Q(1)]
        mu=[sum((exact(i,x)[0] for x in sites),Q(0))/len(sites) for i in range(25)]
        self.assertLessEqual(mu[2],sum(sites)/len(sites))
        for c,b in ((2,3),(2,9),(7,13),(6,21)):
            K=Q(crossing_weight(c,b),S)
            chord=sum(Q(b*(b-1)-i*(i-1),b*(b-1)-c*(c-1)) for i in range(c,b))
            self.assertLessEqual(chord,K)
            self.assertLess(K,chord+Q(1,S))
            for a in mu[c:b+1]:
                for t in (b,24):
                    lower=sum(mu[:c])+(t-c)*a+K*(mu[c]-a)
                    self.assertLessEqual(lower,sum(min(x,a) for x in mu[:t]))

    def test_power_block(self):
        from radius_scaled import block_power
        for n in (0,1,2,63,64,65,127,128,129,285,2048):
            for z in (0,1,M//4096,M//3,M-1,M):
                value=Q(M-z,M)**n*M
                b=block_power(n,z)
                self.assertLessEqual(b,value)
                self.assertLessEqual(value,min(M,b+n//64+1))
        for z in (0,M):
            self.assertEqual(block_power(32767,z),M-z)

    def test_pair_cash(self):
        from math import floor
        from radius_scaled import S, crossing_weight, reprice
        c,b,k,m=3,7,5,13
        terms=[(3,4,11,7,19,-31),(7,5,8,2,14,-3),(11,4,11,21,6,-13)]
        K=crossing_weight(c,b)
        for dual in (-13,0,9):
            cash,prices=reprice(c,b,terms,k,m,17,-23,dual,pair_weight=K)
            expected=dual*S*S*Q(k*M,m)
            for (_,w,*_,fee),(t,_,_,j) in zip(terms,prices,strict=True):
                expected+=S*(w*fee-17*j)
                if t>=b:
                    expected+=S*j*((t-c-Q(K,S))*Q(k*M,m)-23*(t-c))
            self.assertEqual(cash,floor(expected))

    def test_cover_packing(self):
        from radius_scaled_kernel import pair_modules
        row=(80,2,0,(1,0,1,0),1,3,5,M,[])
        cells=[(0,M//2,0,0),(M//2,M,0,0)]
        [(name,source)]=pair_modules([row],cells)
        self.assertIn(f"{(M<<94)+(M//2<<47):#x} 2 = true",source)
        self.assertIn("row0.Passes tab80 := passes signs0",source)
        self.assertIn(name,source)
        self.assertIn("book0.valid = true",source)
        self.assertIn("book0.row tab80",source)
        for bad in (cells[:1],cells[1:],cells[::-1],cells+cells):
            with self.assertRaises(AssertionError):
                list(pair_modules([row],bad))

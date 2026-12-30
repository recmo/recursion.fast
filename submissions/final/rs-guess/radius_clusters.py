"""Directed bounds for stars encoded as subsets of a shared dictionary."""
from fractions import Fraction as F
from math import comb, isqrt

from radius_covariance import S, ceildiv, column


def verify(n, k, m, t, x, b, e, width, rho, step=10):
    # x is the rank exponent and b the dictionary index width.
    p, D = F(m,n), 2**b
    z = 32
    assert (2 + comb(t,2)*2**z*(F(1,2**x)+F(k-1,2**64)))**10 <= 2**23
    assert 3**100 >= 2**158 and F(64,63)**40 <= 2
    assert F(2**e,2**e-1)**(2**(e-1)) <= 2
    assert 1+2**z*comb(t,2) <= 2**60 and 30*t*m*comb(t,2) < 2**77
    assert width % step == 0
    center = column(p,t)[2]
    d = [isqrt(((lo+hi)//2-k*S//m)**2 + rho*S**2//4000) for lo,hi in center]

    def lower(l,r):
        y, (lo,_,u) = l
        w, (hi,_,v) = r
        pair = sum(weight*min(lo[j],hi[j])//100
                   for j,weight in [(2,3200),(3,3358),(4,3458)])
        star = -b*(S-sum(hi))
        rank = 0
        for (a,_),(_,c),q in zip(u,v,d):
            def tangent(j):
                return ((j*m+k*S)//(2*m)-ceildiv((j*m-k*S)**2,4*q*m*m)
                        -ceildiv(q,4)-ceildiv(rho*S**2,16000*q))
            rank += min(tangent(a),tangent(c))
        freq = y if rank >= 0 else w
        return pair+star-23*S//10+x*rank*freq.numerator//freq.denominator

    values = []
    prev = None
    for j in range(-width,width+1,step):
        y = p*(1+F(j,10000))
        cur = y,column(y,t)
        if prev is not None:
            values.append(lower(prev,cur))
        prev = cur
    slope = (values[-1]-values[0])//(2*width)
    score = min(v-slope*(j+(step if slope>0 else 0))
                for v,j in zip(values,range(-width,width,step)))
    prior = D*t*(2*p*e+F(2,2**e))
    edits = t*m*(F(1,40)+F(6,64))
    margin = n*score//S-x*(t-1)*k-ceildiv(prior.numerator,prior.denominator)-ceildiv(edits.numerator,edits.denominator)
    print(m, 'margin in bits before duplicate correction',margin,flush=True)
    assert margin >= 257


if __name__ == '__main__':
    verify(15204352,24838,78859,610,49,15,7,1500,60)
    verify(3801088,1556,4622,2610,53,17,9,500,20)

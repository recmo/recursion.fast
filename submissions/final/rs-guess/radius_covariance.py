"""Directed integer check for the conditional L0 theorem in RadiusCovariance.md."""
from fractions import Fraction as F
from math import comb, isqrt

N, K, M, T = 15204352, 24838, 78859, 565
S = 10**12
RHO = S//100
X = 49


def ceildiv(a, b):
    return -(-a//b)


def column(p, t=T):
    """Enclose binomial probabilities by propagating both rounding directions."""
    a, b = p.numerator, p.denominator
    lo = hi = [S, 0, 0, 0, 0]
    zero, tails = [], []
    for _ in range(t):
        zero.append((lo[0], hi[0]))
        tails.append((max(0, S-sum(hi[:4])), S-sum(lo[:4])))
        lo = [((b-a)*v+a*w)//b for v,w in zip(lo,[0]+lo)]
        hi = [ceildiv((b-a)*v+a*w,b) for v,w in zip(hi,[0]+hi)]
    u = [(max(0,tails[-1][0]-ceildiv(y*h,S)), tails[-1][1]-x*l//S)
         for (x,y),(l,h) in zip(zero,reversed(tails))]
    return lo, hi, u


def denominators():
    # Any positive rational d gives a valid tangent upper bound on sqrt.
    d = []
    for (_,_,u) in (column(F(M,N)*q) for q in (F(92,100), F(108,100))):
        d.append([((x+y)//2-K*S//M)**2 for x,y in u])
    return [isqrt((a+b)//2+RHO*S//4) for a,b in zip(*d)]


def lower(left, right, d):
    """Lower bound on the log reward per site, scaled by S."""
    p, (lo,_,u) = left
    q, (hi,_,v) = right
    # Binomial point masses are unimodal. The last two tail moments increase.
    pair = sum(w*min(lo[j],hi[j])//100 for j,w in [(2,3200),(3,3358),(4,3458)])
    star = -2*(S-sum(hi))-ceildiv(759*(ceildiv(T*q.numerator*S,q.denominator)
                                          -sum(j*x for j,x in enumerate(hi))),100)
    # The tangent is concave in the occupancy probability.
    rank = 0
    for (a,_),(_,b),z in zip(u,v,d):
        def tangent(x):
            return ((x*M+K*S)//(2*M) - ceildiv((x*M-K*S)**2,4*z*M*M)
                    -ceildiv(z,4)-ceildiv(RHO*S,16*z))
        rank += min(tangent(a),tangent(b))
    r = p if rank >= 0 else q
    return pair + star - 2*S + X*rank*r.numerator//r.denominator


def verify(width=1000, step=4):
    assert width % step == 0
    assert 192**100 <= 2**759 and 3**100 >= 2**158
    normalizer = 1+comb(T,2)*2**32*(F(1,2**X)+F(K-1,2**64))
    normalizer += (F(193,192)**T-sum(comb(T,j)*F(1,192)**j for j in range(5)))/4
    assert normalizer <= 4
    d = denominators()
    p = F(M,N)
    grid = []
    for j in range(-width,width+1,step):
        q = p*(1+F(j,10000))
        grid.append((q,column(q)))
    values = [lower(l,r,d) for l,r in zip(grid,grid[1:])]
    # Remove a linear function with zero average over all sites.
    slope = (values[-1]-values[0])//(2*width)
    score = min(v-slope*(j+(step if slope>0 else 0))
                for v,j in zip(values,range(-width,width,step)))
    margin = N*score//S-X*(T-1)*K
    print('margin in bits before duplicate correction',margin)
    assert 1+2**32*comb(T,2) <= 2**50
    assert comb(T,2)*25*T*M < 2**77
    assert margin >= 257


if __name__ == '__main__':
    verify()

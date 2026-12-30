"""Directed integer bounds for RadiusCore.md. Run with assertions enabled."""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, comb, floor, isqrt

from radius_blend import D, S as SCALE, U, log, site, up
from radius_trim import hits, S

n, k, m = 12582912, 24838, 66771
M, t, W = 2**31, 520, 100000
p = Q(m,n)
q, r = 62*D//100, 26*D//10000
F, G = log(2**64,k+W), -log(W,k+W)
assert -1000*n*log(m,n) < 7599*U*(n-m)
# At theta = .56, check the two chords.
theta = Q(14,25)
loss = 7599*(theta-p)*U + 1000*theta*log(25*m,14*n)
assert loss > 800*(theta-p)*U and loss > 1000*(1-theta)*U
gap = 7599*Q(195,1000)-1457
assert 31 < gap*1000/800 < 32


@lru_cache(maxsize=1024)
def stats(y):
    bounds,_ = hits(y,t)
    a,b = y.numerator,y.denominator
    miss = up(S*(b-a)**(t-1),b**(t-1))
    return bounds, S-miss


def certify(j):
    lo,hi = Q(j,1000),Q(j+1,1000)
    missing = (gap-800*lo)/1000
    B = ceil(m*(Q(195,1000)-lo+missing)/(1-p))
    H = floor(m*(1457-6799*hi)/(7599*(1-p)))
    miss = ceil(m*missing)
    w,d = m-B,k-B
    assert 0 < H <= B < k and 0 < d < w
    beta = log(comb(w,d))//(w-d)
    R = log(r,D-r)
    cs = F+2*R+log(q*SCALE,(D-q)*site(r,t)[1])+t*log(D-r,D)-2*beta
    cb = F+R-beta
    assert 0 < cs < 64*U and 0 < cb < 64*U and 0 < beta < 2*U
    # Uniform length and ordered positions, then independent inside masks.
    Kmax = B+t*k
    fee = log(1,B+1)+B*log(1,n)+t*(B*log(7,8)+miss*log(1,7))
    fee += n*log(D-q,D)-(F+G)*(B+t*(k-H))+log(1,Kmax+1)
    fee -= up(100*U*t*m*comb(t,2),M)+280*U

    extra = up(w*(B-H+miss)*S*S,4)+up(n*w*S*S,M)
    def sq(x):
        return (w*x-d*S)**2+w*d*x*(S-x)+extra

    center = stats(p*Q(4,5))[0]
    ds = [isqrt(sq((a+b)//2)) for a,b in center[:-1]]

    def interval(l,h):
        left,nonempty = stats(l)
        right,_ = stats(h)
        total = 0
        for (x,_),(_,y),e in zip(left[:-1],right[:-1],ds,strict=True):
            def tangent(v):
                return (w*v+d*S)//2-up(e,4)-up(sq(v),4*e)
            total += min(tangent(x),tangent(y))
        gain = cs*w*left[-1][0]*h.denominator//h.numerator + cb*total
        gain += beta*t*w*nonempty + fee*S
        # Both corrections have nonpositive site-law mean.
        adj = Q(2620+5*j,1000)*(Q(w,n)/h-1)
        adj += 18*(max(0,1-p/l) if l else 0)-18*hi*m/w
        return gain+floor(adj*t*w*S*U)

    stack = [(Q(0),p),(p,Q(1))]
    count = 0
    while stack:
        l,h = stack.pop()
        count += 1
        if interval(l,h)>0:
            continue
        if h-l < Q(1,10**11):
            raise ValueError((j,float(l/p),interval(l,h)/(t*w*S*U)))
        mid = (l+h)/2
        stack.extend([(l,mid),(mid,h)])
    print(j,B,H,miss,count,flush=True)


if __name__ == '__main__':
    for j in range(32):
        certify(j)

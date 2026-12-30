"""Directed certificate for RadiusCrossing.md. Run with assertions enabled."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, comb
from radius_blend import log, U

n, k, m, N = 12582912, 24838, 64000, 2**20
p, a = Q(m,n), Q(k,m)
# Crossing, mixture in ten-thousandths, multipliers of p/y-1,
# y-a, d_previous-a and a-d_crossing (same scale).
rows = [
    (10, [(10,10000)], 1595,130899,0,195431),
    (16, [(16,5927),(220,485),(240,526),(446,3062)],5779,18748,0,0),
    (26, [(26,4365),(154,119),(168,1913),(532,3603)],7203,0,40679,0),
    (41, [(41,4868),(220,419),(408,948),(446,3765)],8365,0,45832,0),
    (63, [(63,5237),(487,1124),(532,3639)],8668,0,50915,0),
    (99, [(99,5835),(581,4165)],10004,0,57326,0),
    (154,[(154,6782),(532,3218)],13521,0,67796,0),
    (240,[(240,8802),(408,1198)],18910,0,84117,0),
    (374,[(374,10000)],17305,0,98691,0),
    (581,[(581,10000)],13948,0,113391,0),
    (700,[(700,10000)],13948,0,113391,0),
]
D = 2**40
bonus = Q('1.49')


def lg(x):
    return Q(log(x.numerator,x.denominator),U)


@lru_cache(None)
def terms(t):
    q, r = t*p/10, Q(5,t)
    assert 10<=t<=700 and q<Q(".36") and r<=Q(".5")
    A = Q('48.65')+lg(q/(1-q))+2*lg(r)+(t-2)*lg(1-r)
    B = Q('.47')-lg(r/(1-r))
    assert 0<A<50 and 0<B<10 and A+52<110
    e = lg(1-q)/(t*p)
    sd = Q(1+isqrt(D*D//(144*t)),D)
    assert sd < a*(t-1)/t
    base = e-(B+bonus)*a*(t-1)/t-(52-B-bonus)*sd
    base -= Q(110*(t-1),2*N)+Q(304,t*m)
    return A,base


@lru_cache(None)
def stats(t,z):
    # Lower and upper bounds on expected excess per incidence,
    # and lower bound on probability of at least two hits.
    if z==0:
        return Q(0),Q(0),Q(0)
    # Enclose (1-y)^(t-1) by directed squaring.
    l = h = D
    for bit in bin(t-1)[2:]:
        l,h = l*l//D,(h*h+D-1)//D
        if bit=='1':
            l,h = l*(D-z)//D,(h*(D-z)+D-1)//D
    def excess(r):
        return 1-Q(2*D*D-r*(2*D+(t-2)*z),D*t*z)
    return max(0,excess(l)),min(1,excess(h)),max(0,1-Q(h*(D+(t-1)*z),D*D))


def verify(row,prev,target):
    cross,mix,P,Y,H,L = row
    assert sum(w for _,w in mix)==10000 and min(P,Y,H,L)>=0 and (prev or H==0)
    assert all(t>=cross and w>0 for t,w in mix)
    def cover(l,h):
        val = P*(p*D/h-1)+Y*(Q(l,D)-a)
        if H:
            val += H*(stats(prev,l)[0]-a)
        if L:
            val += L*(a-stats(cross,h)[1])
        for t,w in mix:
            A,base = terms(t)
            d,_,s = stats(t,l)
            val += w*(base+A*s*D/(t*h)+bonus*d)
        assert isinstance(val,Q)
        if val >= target*10000:
            return 1
        assert h-l>1,(cross,l,h,float(val/10000))
        mid = (l+h)//2
        return cover(l,mid)+cover(mid,h)
    return cover(0,D)


def check():
    assert (a+1)**9 < 2**77*p**9 and (a+Q(1,N))**9*N < 2**77*p**9
    assert N>m and n+1<=2**24
    assert lg(Q(3,4))>=Q('-.47')
    for c in range(2,5):
        assert 64+lg(Q(1,4096+(k-1)*(c-1)))+Q('.47')*(c-2)>=Q('48.65')
    assert lg(Q(comb(m,k)))>=bonus*(m-k)
    prev = total = 0
    for row in rows:
        cross = row[0]
        assert prev<cross
        cells = verify(row,prev,Q('.15'))
        print(cross,cells)
        total += cells
        prev = cross
    assert 1-2/(prev*p)>=a
    assert terms.cache_info().currsize==17 and total==871
    assert Q(".15")-Q(52,360)>=Q(1,200) and Q(4*m,360)>711
    print(total,terms.cache_info().currsize)


if __name__ == '__main__':
    check()

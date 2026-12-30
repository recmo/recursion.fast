"""Directed checks for RadiusPosterior.md. No third-party dependencies."""
from fractions import Fraction as Q
from math import isqrt

N, K, D, SCALE = 12582912, 24838, 10**6, 10**24
# m, hot and cold endpoints, hot mass bounds, posterior and trace
# ceilings in millionths, guaranteed extra clipped hits.
CASES = (
    (67322,31000,32000,1350,1450,770000,785000,884,76738,6415),
    (67322,30000,34000,1300,1550,765000,790000,2157,77122,1273),
    (72000,37000,39000,1650,1800,730000,755000,674,70658,5745),
)


def up(a,b):
    return (a+b-1)//b


def collision(m,lo,hi,p,q,r,s,d):
    # Upper recurrence for the atom bound with factor 2^-77 left out.
    v = 10**10
    ratio = round((hi/q)**(9/m)*v)+1
    assert ratio**m*q**9 >= v**m*hi**9
    w = up(SCALE*(q*N)**9,(m*D)**9)
    maxcost = [0]*(d+1)
    hot, cold = (m*s)//lo, (m*(D-r))//p
    for j in range(m+1):
        u = d*j//m
        for z in [u,u+1]:
            b = m-abs(d*j-z*m)
            if b<=0:
                continue
            cost = up(w*b*hot**z*cold**(d-z),m*j**z*(m-j)**(d-z))
            maxcost[z] = max(maxcost[z],cost)
        w = up(w*ratio,v)
    return Q(sum(maxcost),SCALE*2**77)


def ceil_sqrt(x):
    return Q(isqrt(x.numerator*SCALE*SCALE//x.denominator)+1,SCALE)


def late(z,i):
    t = 1-(1-z)**(i-1)*(1+(i-1)*z)
    return Q(t.numerator*SCALE//t.denominator,SCALE)


def var(z):
    return z*(1-z)


def peak(z,v):
    return var(min(v,max(z,Q(1,2))))


def check(m,lo,hi,p,q,r,s,cap,trace,target):
    assert 0<p<=q<lo<=hi<D and 0<r<=s<D
    assert (N*(K*2**21+m))**9 < 2**56*(m*m*2**21)**9
    assert (N*(K+m))**9 < 2**77*(m*m)**9
    assert N**9*500 < m**9*2**77
    a = Q(K,m)
    d = 8
    eps = collision(m,lo,hi,p,q,r,s,d)
    R,S = Q(r,D),Q(s,D)
    l,h,x,y = [Q(z,D) for z in [lo,hi,p,q]]
    H = (a-R*l-(1-R)*x+(1-a)*eps)*Q(d+8,9*d)
    assert D*eps<cap and D*H<trace
    extra = 0
    for i in range(2,161):
        lh,uh,lc,uc = [late(z,i) for z in (l,h,x,y)]
        uh += Q(1,SCALE)
        uc += Q(1,SCALE)
        low = R*lh+(1-R)*lc
        high = S*uh+(1-S)*uc
        vh,vc = peak(lh,uh),peak(lc,uc)
        floor = R*min(var(lh),var(uh))+(1-S)*min(var(lc),var(uc))
        vs = (S*vh*h/(1-h)+(1-R)*vc*y/(1-y))/9
        tau = max(vh/(1-h),vc/(1-y))
        reduction = (floor-vs)/9-H*tau
        old = peak(low,high)/9+8*vs/9
        if reduction>0:
            extra += int(m*reduction/(4*ceil_sqrt(max((low-a)**2,(high-a)**2)+old)))
    print(m,lo,hi,float(eps),float(H),extra)
    assert extra>=target


if __name__ == '__main__':
    for row in CASES:
        check(*row)

"""Directed proof for trimmed incidence patterns. See RadiusTrim.md."""
from fractions import Fraction as F
from math import comb, isqrt

from radius_jacobian import upper_log, S as LOG

S = 10**14


def up(a, b):
    return -(-a//b)


def hits(p, t):
    """Intervals for the probability of at least two earlier hits."""
    a,b = p.numerator,p.denominator
    x = y = S
    u = v = 0
    bounds = []
    for _ in range(t):
        u,v = (u*(b-a)+a*x)//b,up(v*(b-a)+a*y,b)
        x,y = x*(b-a)//b,up(y*(b-a),b)
        bounds.append((max(0,S-y-v), S-x-u))
    return bounds, v


def verify(n,k,m,t,W,J,beta,overlap,width,steps):
    assert comb(m,k)**100 >= 1 << (beta*(m-k))
    assert 0 < overlap <= k-1 and n*S < m*2**77
    assert 95*m*t >= 100*n and 105*m < 100*n and 0 <= beta <= 200
    assert (1 << 64) > W+k
    K = (t-1)*k
    # F = log2(q/(W+k)), G = log2((W+k)/W), A = log2(J)
    F0 = 64*LOG-upper_log(W+k)
    G,A = upper_log(W+k,W),upper_log(J)
    assert 100*(F0-2*A) > 2*beta*LOG
    p = F(m,n)
    # Radius of the second-moment tangent at the center.
    def sq(x):
        return (m*x-k*S)**2+overlap*m*x*(S-x)+m*m*S
    ds = [isqrt(sq((l+h)//2)) for l,h in hits(p,t)[0][:-1]]
    def interval(left,right):
        (pl,(low,_)),(pr,(high,one)) = left,right
        total = 0
        for (x,_),(_,y),d in zip(low, high, ds):
            def tangent(v):
                return (m*v+k*S)//2-up(d,4)-up(sq(v),4*d)
            total += min(tangent(x),tangent(y))
        f = pl if total >= 0 else pr
        # Sum over all labels of min(k,A_i), as a contribution per site.
        B = total*f.numerator//(m*f.denominator)
        # A_total = tm - 2s - singletons, where s counts sites hit at least twice.
        return ((100*(F0-2*A)-2*beta*LOG)*low[-1][0]
                +(100*(F0-A)-beta*LOG)*B - beta*LOG*one)//100
    prev = None
    vals = []
    for i in range(-steps,steps+1):
        q = p*(1+F(width*i,10000*steps))
        cur = q,hits(q,t)
        if prev is not None:
            vals.append(interval(prev,cur))
        prev = cur
    slope = (vals[-1]-vals[0])//(2*steps)
    local = min(v-slope*(i+(slope>0)) for i,v in zip(range(-steps,steps),vals))
    # ln(2) >= 2(1/3+1/81+1/1215+1/15309) > 1/1.443
    assert 2*sum(F(1,j*3**j) for j in (1,3,5,7)) > F(1000,1443)
    fee = F(1443,1000)*(F(1,J)-F(1,2*J**2)+F(1,3*J**3))
    assert fee > 0
    margin = (local*n//S - (F0+G)*K - upper_log(K+1))//LOG
    margin += beta*t*m//100 - up(n*t*fee.numerator,fee.denominator)
    print(m,overlap,width,'net margin',margin,flush=True)
    assert comb(t,2)*100*t*m < 2**77
    assert margin >= 265


if __name__ == '__main__':
    verify(15204352,24838,78859,646,56000,242,131,24837,500,128)
    verify(3801088,1556,4622,2591,3050,1024,138,220,500,128)

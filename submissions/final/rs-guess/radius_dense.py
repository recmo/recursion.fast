"""Directed check of RadiusDense.md."""
import json
from math import comb
from pathlib import Path

from radius_blend import D, S, U, increments, log, power, up


def site_gain(x, t, pair):
    # Bound P(C=i) from above starting at i=0. The left endpoint
    # never equals D. Each recursive step rounds up.
    z = D-x
    _, mass = power(x,t)
    tail = S-mass
    score = 0
    for i in range(1,min(17,t)):
        mass = up(mass*(t+1-i)*x,i*z)
        tail = max(0,tail-mass)
        if not tail:
            break
        score += tail*(pair if i==1 else increments[i])
    return score


def check(n,k,m,B,h,dual,terms):
    N = 2**28
    assert 0 < h <= k <= B < m < n and dual >= 0
    w, W = m-h, k//3
    assert W>=2 and 2*B<n
    F = log(1<<64,k+W)
    rates = []
    for weight,t,f in terms:
        assert weight>0 and 2<=t<=N and f>0
        K = B-k+t*(k-h)
        a,b = t*w*f,1000*n
        pair = F+log(a,b*comb(t,2))
        assert pair>0 and a<=b*(k+W)
        fee = (n*log(b,a+b)+log(1,B-h+1)+B*log(100*B,272*n)
               +t*log(1,comb(B,h))+K*log(W,1<<64)+log(1,K+1)
               -U*(281+up(64*w*comb(t,2),N)))
        rates.append((weight,t,pair,fee))
    left = 0
    best = None
    while left < D:
        right = min(D,left+max(1,left//512))
        val = dual*U*S*(w*D-n*right)//(n*right)
        for weight,t,pair,fee in rates:
            gain = w*D*site_gain(left,t,pair)//right
            val += weight*(gain+S*fee)//(t*w)
        best = val if best is None else min(best,val)
        left = right
    cap = 2**(76 if k==101 else 77)
    d = B
    num, den = (B-h+1)*N, cap
    while 2*(d+2-h)*num*(d+1) <= den*(d+1-h):
        d += 1
        num *= d
        den *= d-h
    assert 2*(d-h+1)*num <= den and d < n
    print(m,B,h,len(terms),best*10**6//(S*U*10**7),d,flush=True)
    assert best>0


if __name__ == '__main__':
    rows = json.loads(Path(__file__).with_suffix('.json').read_text())
    assert len(rows)==12 and sum(len(r[-1]) for r in rows)<256
    for row in rows:
        check(*row)

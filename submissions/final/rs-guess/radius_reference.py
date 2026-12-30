"""Directed mixture check for RadiusReference.md."""
import json
from math import comb
from pathlib import Path

from radius_blend import D, S, U, log, site, up

M = 10**7


def verify(n,k,total,m,data,steps=256):
    h, dual, zero, rows = data
    assert 0 < h < k < m <= n and dual >= 0 and zero == 0
    w = total-k+1
    N = 2**(46 if total==228 else 40)
    assert 0 < len(rows) <= 64
    tests = []
    for weight,t,f,W in rows:
        assert weight > 0 and t >= 2 and f > 0 and 2 <= W < 2**64-k
        K = t*(k-h)
        # z = f*t*w/(1000*n)
        a,b = f*t*w, 1000*n
        assert a < 4*b
        pair = log((1<<64)*m*a, ((k+W)*m-h*h)*b*comb(t,2))
        assert pair>0
        fee = n*log(b,b+a)+K*log(W,1<<64)+log(1,K+1)
        if t<=20:
            # Bernoulli support with mean m*[1-x^t-(1-x)^t].
            l = m**t-h**t-(m-h)**t
            d = m**(t-1)
            assert 0 < l < d*n//2
            fee += (l*log(l,d*n*((1<<t)-2))+(d*n-l)*log(d*n-l,d*n))//d
        else:
            fee += m*log(100*m,272*n)+t*log(1,comb(m,h))
        fee -= U*(281+up(66*n*comb(t,2),N))
        tests.append((weight,t,pair,fee))
    left = 0
    minimum = None
    while left < D:
        right = min(D,left+max(1,left//steps))
        v = dual*U*S*(w*D-n*right)//(n*right)
        for weight,t,pair,fee in tests:
            H,_,_,bonus = site(left,t)
            gain = w*D*(H*pair+bonus)//right
            v += weight*(gain+S*fee)//(t*w)
        minimum = v if minimum is None else min(minimum,v)
        left = right
    print(m,h,'trials',len(rows),'margin ppm',minimum*10**6//(S*U*M))
    assert minimum > 0


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_suffix('.json').read_text())
    verify(14155776,21734,48902,48902,data[0])
    verify(4980736,1362,3065,2850,data[1])
    verify(4980736,1362,3065,2450,data[2])
    verify(2490368,101,228,144,data[3])

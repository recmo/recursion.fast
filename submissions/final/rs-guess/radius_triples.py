"""Directed mixture check for RadiusTriples.md."""
import json
from math import comb
from pathlib import Path

from radius_blend import D, S, U, log, site, up

M = 10**7


def verify(n,k,total,m,data,steps=512, *, hybrid_bits=None, frequency_limit=D):
    h, dual, zero, rows = data
    assert 0 < h < k < m <= n and dual >= 0 and zero == 0
    w = total-k+1
    N = 2**(hybrid_bits or 40)
    top = k-1
    assert 2*top < m
    assert 0 < len(rows) <= 64
    tests = []
    for weight,t,f,W in rows:
        assert weight > 0 and t >= 2 and f > 0 and 0 < abs(W) < 2**64-k
        K = t*(k-h)
        # z = f*t*w/(1000*n)
        a,b = f*t*w, 1000*n
        g = -W*t*w if W<0 else 0
        if g:
            assert t == 3 or (hybrid_bits and t > 3)
            W = 1
        assert a+g < 4*b
        pair = log((1<<64)*m*a, ((k+W)*m-h*h)*b*comb(t,2))
        bonus3 = 0
        if g and hybrid_bits:
            F = log((1<<64)*m,k*m-h*h)
            pair = F+log(a,b*comb(t,2))
            bonus3 = F+log(g,a)
            assert bonus3 > 0
        elif g:
            pair = log((1<<64)*a,k*b*3)
            bonus3 = log((1<<128)*g,k*k*b)
            assert bonus3 >= pair
        assert pair>0
        fee = n*log(b,b+a+g)+K*log(W,1<<64)+log(1,K+1)
        if t<=20:
            # Bernoulli support with mean m*[1-x^t-(1-x)^t].
            l = m**t-top**t-(m-top)**t
            d = m**(t-1)
            assert 0 < l < d*n//2
            fee += (l*log(l,d*n*((1<<t)-2))+(d*n-l)*log(d*n-l,d*n))//d
        else:
            fee += m*log(100*m,272*n)+t*log(1,comb(m,top))
        fee -= U*(281+up((66*t*w if hybrid_bits else 132*n)*comb(t,2),N))
        tests.append((weight,t,pair,fee,bonus3))
    left = 0
    minimum = None
    assert 0 < frequency_limit <= D
    while left < frequency_limit:
        right = min(frequency_limit,left+max(1,left//steps))
        v = dual*U*S*(w*D-n*right)//(n*right)
        for weight,t,pair,fee,bonus3 in tests:
            H,_,_,bonus = site(left,t)
            if bonus3 and hybrid_bits:
                bonus += bonus3*S*left**3//D**3
            elif bonus3:
                bonus = (bonus3-pair)*S*left**3//D**3
            gain = w*D*(H*pair+bonus)//right
            v += weight*(gain+S*fee)//(t*w)
        minimum = v if minimum is None else min(minimum,v)
        left = right
    print(m,h,'trials',len(rows),'margin ppm',minimum*10**6//(S*U*M))
    assert minimum > 0


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_suffix('.json').read_text())
    verify(14155776,21734,48902,48902,data[0])
    verify(4980736,1362,3065,3065,data[1])

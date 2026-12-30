"""Directed integer check for RadiusAnchor.md."""
import json
from math import comb
from pathlib import Path

from radius_triples import verify
from radius_blend import D, S, U, log, site, up

n, k, total = 2490368, 101, 228
def check(anchors, m, bits, divisor):
    suffix = '' if anchors == 1 else '2'
    def read(name):
        return json.loads(Path(__file__).with_name(name+suffix+'.json').read_text())
    h, dual, zero, rows = read('radius_anchor')
    w, N = total-k+1-anchors, 2**25
    assert h == k-anchors and dual >= 0 and zero == 0
    assert D % divisor == 0 and divisor == 2**(divisor.bit_length()-1)
    rare = read('radius_rare')
    assert rare[0] == h and len(rare[3]) <= 16
    # Drop one outside mark before the two-anchor rare test.
    rare_bits = bits-(anchors-1)*(divisor.bit_length()-1)
    verify(n,k,total+1-anchors,total,rare,hybrid_bits=rare_bits,frequency_limit=D//divisor)
    assert 2**bits * comb(m,h) >= divisor**anchors * N * comb(total,h)
    assert 0 < len(rows) <= 20
    tests = []
    for weight,t,f,W in rows:
        assert weight > 0 and t >= 3 and f > 0 and (W == 1 or W < 0)
        a,b = f*t*w, 1000*n
        g = max(0,-W)*t*w
        assert a+g < 4*b
        F = log((1<<64)*m,(2 if g else 1)*(k*m-h*h))
        if anchors == 2 and g:
            F = log(1<<64,500)
        pair = F+log(a,b*comb(t,2))
        triple = F+log(g,a) if g else 0
        assert pair > 0 and triple >= 0
        fee = n*log(b,b+a+g)+log(1,n**anchors)-(anchors-1)*65*U
        if t<=20:
            l = m**t-h**t-(m-h)**t
            d = m**(t-1)
            assert 0 < 2*l < d*n
            fee += (l*log(l,d*n*((1<<t)-2))+(d*n-l)*log(d*n-l,d*n))//d
        else:
            fee += m*log(100*m,272*n)+t*log(1,comb(m,h))
        fee -= U*(281+up((66*t if g else 66)*w*comb(t,2),N))
        tests.append((weight,t,pair,fee,triple))

    left = 0
    minimum = None
    while left < D:
        right = min(D,left+max(1,left//512))
        v = dual*U*S*(w*D-n*right)//(n*right)
        for weight,t,pair,fee,triple in tests:
            H,_,_,bonus = site(left,t)
            bonus += triple*S*left**3//D**3
            gain = w*D*(H*pair+bonus)//right
            v += weight*(gain+S*fee)//(t*w)
        minimum = v if minimum is None else min(minimum,v)
        left = right
    print(m,h,'trials',len(rows),'margin ppm',minimum*10**6//(S*U*10**7))
    assert minimum > 0


if __name__ == '__main__':
    check(1, 200, 54, 8)
    check(2, 190, 71, 32)

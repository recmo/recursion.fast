"""Directed integer arithmetic shared by the radius certificates."""
from functools import lru_cache
from math import comb

D, S, U = 10**8, 10**16, 2**24


def log(a,b=1):
    """Lower bound on U log2(a/b) by binary squaring."""
    assert min(a,b)>0
    e = a.bit_length()-b.bit_length()
    if a << max(-e,0) < b << max(e,0):
        e -= 1
    v = (a << (80+max(-e,0)))//(b << max(e,0))
    assert 2**80 <= v < 2**81
    for _ in range(24):
        v = (v*v)>>80
        e *= 2
        if v >= 2**81:
            v >>= 1
            e += 1
    return e


def up(a,b):
    return -(-a//b)


@lru_cache(maxsize=60000)
def power(x,t):
    """Bracket S (1-x/D)^t."""
    a = b = S
    for i in bin(t)[2:]:
        a,b = a*a//S,up(b*b,S)
        if i=='1':
            a,b = a*(D-x)//D, up(b*(D-x),D)
    return a,b


def positive(coeff, left, right):
    """Clear (1+z)^d after x=(left+right*z)/(1+z)."""
    d = len(coeff) - 1
    shifted = [
        sum(coeff[j] * comb(j, i) * left ** (j - i) for j in range(i, d + 1))
        * (right - left) ** i
        for i in range(d + 1)
    ]
    for h in range(d + 1):
        assert sum(shifted[i] * comb(d - i, h - i) for i in range(h + 1)) >= 0

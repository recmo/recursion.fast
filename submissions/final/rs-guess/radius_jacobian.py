"""Directed counts for the polynomial incidence test in RadiusJacobian.md."""
from fractions import Fraction as F
from math import ceil

S = 1024


def upper_log(a, b=1):
    """Integer upper bound for S log2(a/b), with positive integers a,b."""
    v = F(a, b)**S
    delta = v.numerator.bit_length()-v.denominator.bit_length()
    return delta + (v > F(2)**delta)


def verify(n, k, m, t, pct, single, W):
    K = (t-1)*k
    c = ceil(F(n*pct,100))
    Q = t*m - ceil(F(n*single,100))
    assert 0 < Q <= n*t//2
    assert min(Q-c,K) >= 1
    # Number of incidence masks, pivots, choices of rank and isolated roots.
    mask = Q*upper_log(272*n*t,100*Q)
    roots = c*upper_log(W+k) + K*upper_log(W+k,W)
    expense = mask + n*S + upper_log(K+1) + roots
    margin = (64*c*S-expense)//S
    print(m,'c',c,'mask limit',Q,'margin (bits)',margin)
    assert margin >= 264


if __name__ == '__main__':
    verify(15204352,24838,52605,1003,75,0,54210)
    verify(3801088,1556,4622,1998,56,0,2272)
    verify(2752512,101,256,30536,76,15,149)

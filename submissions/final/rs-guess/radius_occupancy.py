"""Directed bounds for RadiusOccupancy. No frequency grid or simulation."""
from fractions import Fraction as Q
from math import comb, isqrt

from radius_blend import U, log
from radius_budget import CASES
from radius_multidegree import S, masses


def check(case, t, w, coverage, targets):
    n,k,m,b = case
    F = 64-w
    K = (t-1)*k
    assert (64*(n+t*m)+b*t+4)*comb(t,2) < 1<<b and n+1 <= 1<<24
    prob = masses(t,m,n)
    empty = Q(log(prob[0]+prob[1],S),U*F)
    credit = Q(b,F*(m-k+1))
    # Bound the increase in log degree from occupancy four onwards.
    assert 100*log(3,4) >= -47*U
    beta = (Q(47,100)-Q(log(m,n-m),U))/F-credit
    # Use the same lower log odds in both parts of the line.
    def anchored(c):
        degree = (1<<w)+(k-1)*(c-1)
        bits = 64*U+log(1,degree)+c*log(m,n-m)+t*log(n-m,n)
        return Q(bits,U*F)+c*credit+beta*(c-2)-empty
    alpha = min(map(anchored,range(2,5)))
    delta = 1-alpha-beta
    assert min(alpha,beta,delta)>0
    base = n*empty-t*(k-1)*credit-Q(305,F)
    # Exact first moment for total hits; only the 0 and 1 masses enter.
    gap = t*m-2*n+n*Q(2*prob[0]+prob[1],S)-K
    assert gap>0
    rad = gap**2+Q(t*m*m,4)
    deficit = (isqrt(rad.numerator//rad.denominator)+1-gap)/2
    raw = base+alpha*(t*m-n+n*Q(prob[0],S)-K)-beta*K-delta*deficit
    trimmed = base+alpha*n*Q(coverage,1000)-beta*K-(1-beta)*deficit
    print(t, int(1000*delta), int(raw),coverage,int(trimmed),sum(prob[2:])*1000//S)
    assert all(x >= y for x,y in zip((1000*delta,raw,trimmed),targets,strict=True))


if __name__ == '__main__':
    bounds = [(259,909537,138187),(292,259502,60411),(329,76207,24159)]
    for args in zip(CASES,[1282,6001,36358],[12,7,1],[870,820,790],bounds,strict=True):
        check(*args)

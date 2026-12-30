"""Directed counting improvements from RadiusClosure.md."""
from math import comb as binomial
from functools import lru_cache
from fractions import Fraction as Q
from radius_crossing import lg,n
from radius_shorten import check,data

k = 24838
comb = lru_cache(None)(binomial)


def evaluate(cases,m,rate,price):
    theta = Q(price-15,49)
    assert 15<price<=64 and n*lg(Q(32767,32768))>=-555
    # Extra charges for mixing and for chance of an accidental match.
    assert 2*(len(cases)) <= 32 and 1-Q(n,2**64)>Q(1,2)
    points = []
    previous = 0
    for gap in [*range(5000,m-k,5000),m-k]:
        L = k+gap
        old = lg(Q(comb(L,k)))
        best = old
        for g,j,b in cases:
            if g>previous:
                continue
            intercept = lg(Q(comb(k,j)))+j*lg(Q(rate-1))-b
            assert theta*intercept-(1-theta)*555 >= 0
            short = lg(Q(comb(L,k-j)))+j*lg(Q(rate-1))-b
            best = max(best,theta*short+(1-theta)*(old-555))
        previous = gap
        points.append((best/gap,int(best-old)))
    slope = min(s for s,_ in points)
    print(m,rate,price,int(1000*slope),points[-1][1])
    return int(1000*slope)


@lru_cache(None)
def auxiliaries():
    cases = []
    trials = 0
    for row in data:
        cap,count = check(*row)
        trials += count
        cases.append((*row[:2],cap))
    assert trials==286
    assert cases==sorted(cases) and max(j for _,j,_ in cases)==16000
    assert n*lg(Q(32767,32768))>=-555 and len(cases)<=16 and 2*n<2**64
    return cases


@lru_cache(None)
def slot_credit(m, W, r):
    """Lower chord slope and short-branch weight in radius_blend units."""
    from radius_blend import D, U, log
    theta = (log(1<<64,W)-15*U)//49
    odds = -log(D-r,r)
    assert 0<theta<U
    previous = 0
    ans = 10*U
    for gap in [*range(5000,m-k,5000),m-k]:
        L = k+gap
        old = log(comb(L,k))
        best = old
        for g,j,b in auxiliaries():
            if g>previous:
                break
            if (log(comb(k,j))-j*odds-b*U)*theta < (U-theta)*555*U:
                continue
            short = log(comb(L,k-j))-j*odds-b*U
            best = max(best,(theta*short+(U-theta)*(old-555*U))//U)
        previous = gap
        ans = min(ans,best//gap)
    return ans,theta


if __name__ == '__main__':
    cases = auxiliaries()
    for m,expected in [(67322,[2039,2106,2171,2253,2322,2417,2517,2635]),
                       (74000,[1866,1925,2000,2075,2165,2261,2388,2511])]:
        got = [evaluate(cases,m,r,p) for r in (20,30,50,100) for p in (48,52)]
        assert got == expected
        print("original slope",int(1000*lg(Q(comb(m,k)))/(m-k)))

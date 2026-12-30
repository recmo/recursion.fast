"""Directed checks for RadiusMultidegree.md. Run after radius_flats.py."""
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import json

from radius_blend import U, log, up
from radius_flats import CASES

S = 10**22
L = 512
# t, log2 W, quadratic losses at 0, 1/5, 2/5, 1 and excess in thousandths
PARAMS = [(934,12,(540,335,155,285),300), (5252,7,(535,320,135,270),170),
          (35100,1,(515,290,95,250),27), (965,12,(560,350,165,310),280),
          (4950,7,(490,300,125,220),230), (31230,1,(450,255,80,180),125)]


def masses(t,x,d):
    """Lower masses for 0..10, with the last bucket containing all >=10."""
    assert 0<=x<d
    y = d-x
    lo = hi = S
    for bit in bin(t)[2:]:
        lo,hi = lo*lo//S,up(hi*hi,S)
        if bit=='1':
            lo,hi = lo*y//d,up(hi*y,d)
    terms = [lo]
    total = hi
    for i in range(1,10):
        a,b = (t+1-i)*x,i*y
        lo,hi = lo*a//b,up(hi*a,b)
        terms.append(lo)
        total += hi
    return terms+[max(0,S-total)]


def expectation(values,probs):
    return (sum(v*p for v,p in zip(values,probs,strict=True))
            + min(values)*(S-sum(probs)))//S


def minorant(values,loss,t,m,n,grid,*,with_slope=False):
    # Units U for values and the affine-quadratic lower bound.
    slope = expectation([(b-a)*t*m//n for a,b in zip(values,values[1:])]+[0],
                        masses(t-1,m,n))
    q = up(loss*U,1000)
    base = min(expectation(values,probs)-up(slope*(i-L),L)
               +q*(i-L)**2//(L*L) for i,probs in enumerate(grid))
    diff = max([0]+[c-2*b+a for a,b,c in zip(values,values[1:],values[2:]+[values[-1]])])
    base -= up(diff*t*(t-1)*m*m+2*q*n*n,8*L*L*n*n)
    assert slope<=38*q and base+19*slope-361*q<=min(values)
    return (base,slope,q) if with_slope else (base,q)


def check(case,rows,params):
    n,k,m,cap,_ = case
    t,w,losses,eps = params
    grid = [masses(t,i*m,n*L) for i in range(20*L+1)]
    probs = grid[L]
    denom = 64-w
    empty = log(probs[0]+probs[1],S)//denom
    score = [empty]*2+[log(probs[i]<<64,S*comb(t,i)*((1<<w)+(k-1)*(i-1)))//denom
                       for i in range(2,11)]
    assert max(score)<=2*U and 64*n*comb(t,2) < 1<<cap
    late = [max(i-2,0)*U for i in range(11)]
    knots = [0,200,400,1000]
    lines = [minorant([a+h*b//1000 for a,b in zip(score,late)],loss,t,m,n,grid)
             for h,loss in zip(knots,losses,strict=True)]
    bounds = [1,up(n-k+1,m-k+1)]+[row[0] for row in rows]
    debit = sum(Q(8*n*t*bounds[i-2],i*(1<<cap)) for i in range(2,11))
    for e in [20,eps]:
        points = [n*Q(1000*base-q*e,1000*U)-Q(h*(t-1)*k,1000)
                  for h,(base,q) in zip(knots,lines)]
        lower = []
        for i,j,x,y in zip(knots,knots[1:],points,points[1:]):
            for h in range(i,j):
                z = h if h>=500 else h+1
                cost = Q(isqrt(z*(1000-z)*t*m*m)+1,2000)
                lower.append(x+(y-x)*Q(h-i+(y<x),j-i)-cost)
        gain = min(lower)-Q(281,denom)-debit
        print(n,t,e,int(gain),flush=True)
        assert gain>1


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('radius_flats.json').read_text())
    for item in zip(CASES,data,PARAMS,strict=True):
        check(*item)

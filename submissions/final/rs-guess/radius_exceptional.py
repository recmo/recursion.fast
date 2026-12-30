"""Directed checks of the list restrictions in RadiusExceptional.md."""
from fractions import Fraction as Q
import json
from math import comb, isqrt
from pathlib import Path

from radius_blend import U, log, up
from radius_budget import CASES
from radius_flats import check as check_flats
from radius_multidegree import S, L, masses, minorant

# sample size, log2 W, quadratic penalties, affine dimension and max width/k
PARAMS = [(1282,12,(700,425,225,645),22,2),
          (6001,7,(605,360,135,380),22,4),
          (36358,1,(520,300,100,255),11,7)]
MIN_IMAGES = ((418990,402913), (173374,89712), (50562,24890))
KNOTS = [0,200,400,1000]


def check(case,rows,settings,minimum):
    n,k,m,cap = case
    t,w,losses,rank,width = settings
    trials = check_flats((*case,rank),rows)
    grid = [masses(t,i*m,n*L) for i in range(20*L+1)]
    probs = grid[L]
    F = 64-w
    empty = log(probs[0]+probs[1],S)//F
    score = [empty]*2
    for i in range(2,11):
        charge = comb(t,i)*((1<<w)+(k-1)*(i-1))
        score.append(log(probs[i]<<64,S*charge)//F + U*cap*i//((m-k+1)*F))
    assert (64*n+cap*t+4)*comb(t,2) < 1<<cap
    assert n+1 <= 1<<24 and 2*t < 1<<cap
    late = [max(i-2,0)*U for i in range(11)]
    lines = [minorant([a+h*b//1000 for a,b in zip(score,late)],loss,t,m,n,grid,
                      with_slope=True)
             for h,loss in zip(KNOTS,losses,strict=True)]
    bounds = [1,up(n-k+1,m-k+1)]+[row[0] for row in rows]
    debit = sum(Q(8*n*t*bounds[i-2],i*(1<<cap)) for i in range(2,11))
    costs = [Q(isqrt((h+(h<500))*(1000-h-(h<500))*t*m*m)+1,2000)
             for h in range(1000)]
    def lower(mult,part,end,excess):
        # q is the midpoint of the band on mean hits per exceptional site
        H = mult*k
        q = Q(2*part+1,32*mult)
        a = Q((part+end)*k,16*m)
        hits = t*m*a
        fee = (hits*log(q.numerator,q.denominator)
               +(t*H-hits)*log(q.denominator-q.numerator,q.denominator)
               +H*log(H,3*n))/(U*F)
        mean_sq = a*a + excess*(1-a)**2
        points = [n*(base-slope*a-coef*mean_sq)/U + Q(h,1000)*(hits-H-(t-1)*k)
                  for h,(base,slope,coef) in zip(KNOTS,lines,strict=True)]
        values = []
        for i,j,x,y in zip(KNOTS,KNOTS[1:],points,points[1:]):
            for h in range(i,j):
                values.append(x+(y-x)*Q(h-i+(y<x),j-i)-costs[h])
        return (min(values)+fee-debit-Q(305,F)
                +(hits-t*(k-1))*cap/((m-k+1)*F))
    for mult,required in zip([1,width],minimum,strict=True):
        gain = min(lower(mult,i,end,Q(1,50)) for i in range(16) for end in [0,1])
        print(n,mult,int(gain),flush=True)
        assert gain >= required
        trials += 16
    return trials


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('radius_budget.json').read_text())
    total = sum(check(*item) for item in zip(CASES,data,PARAMS,MIN_IMAGES,strict=True))
    print("trials",total)
    assert total == 291

"""Directed rank bounds for RadiusForce.md."""
from pathlib import Path
import json
from math import comb

from radius_blend import log, up, power, D, S, U

A = 10**7


def trial(n,k,m,t,W,zn,zd,rates):
    assert 2 <= W < 2**64-k and 2 <= t < 2**16
    assert 0 < zn and 0 < zd and comb(t,2)*64*n < 2**76
    K = (t-1)*k
    F = 64*U+log(1,W+k)
    fee = K*log(W,W+k)+log(1,K+1)+n*log(zd,zn+zd)-281*U
    coeff = []
    for a,b,w in rates:
        assert 0<a<b and w>=1
        g = F+log(zn,zd*w)+t*log(b-a,b)
        h = log(a,b-a)
        coeff.append((g,h*t))
    assert F > 0

    def gain(l,r):
        # H/y at both endpoints. Monotonicity is only used for H.
        _,b = power(l,t-1)
        a,_ = power(r,t-1)
        low = max(0,S-up(b*(D+(t-1)*l),D))
        high = min(S,S-a*(D+(t-1)*r)//D)
        lower = low*D//r
        upper = up(high*D,l) if l else up(S*comb(t,2)*r,D)
        v = max(g*(lower if g>=0 else upper)+h*(S-b if h>=0 else S-a)
                for g,h in coeff)
        return (m*v+fee*S)//n

    # Uniform bound on the pattern cost for the single-rate case.
    cap = None
    if len(coeff)==1:
        g,h = coeff[0]
        cap = up(n*max(0,F-g)+m*max(0,-h)-fee,F)
    return gain,F*K,cap


def segments():
    lo=0
    while lo<D:
        hi=min(D,lo+max(1,lo//1024))
        yield lo,hi
        lo=hi


def adaptive(n,k,m,dual,terms):
    assert dual>=0
    tests=[]
    for weight,t,f in terms:
        assert weight>0 and f>0
        rates=[(min(2**j*t,t*t-1),t*t,j*(j+1)) for j in range(1,13)]
        gain,den,_=trial(n,k,m,t,k*16,m*t*f,n*100,rates)
        tests.append((weight,gain,den))
    def score(l,h):
        total = dual*S*(m*D-n*h)//(n*h)
        for w,g,den in tests:
            total += w*n*g(l,h)//den
        return total
    # For 0 < y <= 1/D the pair union bound supplies the upper bound.
    result = min(score(l,h) for l,h in segments())
    print(m,'uniform ppm',result*10**6//(S*sum(w for w,_,_ in tests)),flush=True)
    return result*10**6//(S*sum(w for w,_,_ in tests))


def moment(n,k,m,t,W,q,r,d,e):
    gain,_,cap=trial(n,k,m,t,W,q,1000-q,[(r,D,1)])
    def score(l,h):
        return (gain(l,h)+d*U*S*(m*D-n*h)//(1000*n*h)
                + e*U*S*(10*n*l-11*m*D)//(10000*m*D))
    v=min(score(l,h) for l,h in segments())
    free=1+v*n//(S*(64*U+log(1,W+k)))
    assert free>0 and d>=0 and e>=0
    bounds=free,(free+k-1)//k,min(t-1,(n+cap-m-1)//(m-k))
    print(m,'moment',*bounds,flush=True)
    return bounds


if __name__=='__main__':
    rows=json.loads(Path(__file__).with_name('radius_force.json').read_text())
    assert len(rows)==5 and sum(len(row[-1]) for row in rows)==31
    for row,marks,ppm in zip(rows,[52605,2354,4622,256,78859],[63811,28824,73847,23251,107381]):
        assert row[2]==marks and adaptive(*row)>=ppm
    assert moment(15204352,24838,52605,1020,59000,868,387117,2695,25584) == (1525462, 62, 948)
    assert moment(3801088,1556,2354,3213,4921,591,90414,4638,12291) == (570686, 367, 3212)
    assert moment(3801088,1556,4622,2632,2496,829,140702,3221,25274) == (400393, 258, 2112)
    assert moment(2752512,101,256,25400,161,683,12329,3764,18154) == (191148, 1893, 25399)
    assert moment(15204352,24838,78859,617,42204,830,599820,3528,23248) == (2813682, 114, 455)

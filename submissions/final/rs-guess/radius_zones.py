"""Directed integer checks for RadiusZones.md. Run with assertions enabled."""
import argparse
from math import comb,isqrt
from functools import lru_cache
from radius_blend import log,U,up
from radius_closure import slot_credit
from radius_moments import minorants,SCALE

k,m,n,t,W,N=24838,67322,12582912,1363,1683,2**23
D=10**9
f,r=20000000,9690000
F,P=log(2**64,k+W),-log(W,2**64)
lift = False
if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lift",action="store_true",help="Verify the wider ranges in RadiusLift.md")
    lift = parser.parse_args().lift
if lift:
    from radius_lift import lifted_credit
    beta = lifted_credit(W,r)
else:
    beta = slot_credit(m,W,r//10)[0]
cb=F+log(r,D-r)-beta
ca=P-F
cf,cr=log(D-f,D),log(D-r,D)
a0=F+log(141,429)+2*log(f,D)
a1=F+log(430,429*comb(t,2))
assert 1000*log(m*m,n*(m+k))+77*116*U>0
assert 1000*log(m*m,n*k)+54*116*U>0 and N>m
assert ca>0 and cb>0 and 0<a0<40*U and 0<a1<30*U
assert cf<cr<0 and 0<beta<4*U
assert max(a0, (cr-cf)*t, a1+2*U)+beta+ca+cb<=160*U
assert comb(t,2)<2**21 and 100*f==2*D and 100000*r==969*D
rows=minorants(k,m,116).tolist()


@lru_cache(6)
def tables(y):
    z=D
    h=[];o=[]
    for i in range(t+1):
        # z lower to D(1-y)^i
        o.append(D-z)
        h.append(D-z-i*y*prev//D if i else 0)
        prev=z
        z=z*(D-y)//D
    return o,h


def prob(y,first=False):
    a=tables(y)[0 if first else 1]
    return [max(0,v-i-1-(i*i*y//D+1 if not first else 0)) for i,v in enumerate(a)]


@lru_cache(None)
def cold(l,h):
    H=prob(l)[-1]
    total=a1*H
    for i in range(3,20):
        w=comb(t,i)*l**i*(D-h)**(t-i)//(D**(t-1))
        total+=w*log(comb(i,2))
    return total//h


@lru_cache(None)
def clip(x,l,first):
    # After thinning, use the lower mass and frequency throughout.
    lo = prob(l,first)
    hi = tables(l)[int(not first)]
    total=0
    for i in range(1,t):
        u=lo[i]*x//D
        v=up(hi[i]*x,D)
        e=up(116*v*(D-lo[i])*l,1000*D*(D-l))
        lower=u*k//m
        bounds=[]
        for w in [u,v]:
            q=(w*m-k*D)**2+up(116*w*(D-w)*m*m,1000)
            q+=up(884*e*D*m*m,1000)
            term=(w*m+k*D-isqrt(q)-1)//(2*m)
            bounds.append(term)
        best=min(bounds)
        for c,b,g in rows:
            best=max(best,min(c*(D//SCALE)+(b*w*D-g*(w*w+D*e))//(100000*D) for w in (u,v)))

        total+=max(lower,best)
    return total


def run(x,z,l,h,g,j):
    assert 0<x<=z<=D and 0<g<j<l<h<D and cr*D+beta*l>0
    B,A=[clip(x,l,fst) for fst in [False,True]]
    def frequent(y):
        return (beta*t + ((a0-2*beta-2*cf+t*cr)*D)//y
                + (2*(cf-cr)*D**2)//(y*y))
    hotbits = min(frequent(l),frequent(h)) - up(a0*(D-prob(l)[-1]),l)
    coldbits=min(cold(v,v+1000) for v in range(g,j,1000))
    price=min(v*hotbits+(D-v)*coldbits for v in [x,z])
    fixed=n*log(429,1000)-P*(t-1)*k-(8 if lift else 6)*U*t-up(160*U*m*comb(t,2),N)-280*U
    score=(m*(price+cb*B+ca*A))//D+fixed
    # Outliers may use the pair description for zero guaranteed gain.
    assert hotbits>0 and coldbits>hotbits
    assert score>0
    return score//U,score//coldbits


if __name__=="__main__":
    # Mass and frequent endpoints in thousandths, other endpoints
    # in millionths. The last two columns reproduce the paper.
    table = [
        (740,760,24,50,1000,1700,18436244,1541),
        (760,780,24,50,1000,1700,12776155,1067),
        (780,800,24,50,1000,1700,6314162,527),
        (800,820,26,50,1000,1700,2928986,243),
        (820,840,30,50,1000,1700,1058894,87),
    ] if lift else [
        (750,770,27,34,1050,1600,6758904,558),
        (770,780,27,34,1050,1600,4968303,410),
        (780,790,27,34,1050,1600,1023789,83),
        (790,800,28,33,1100,1500,368115,29),
        (800,804,29,33,1150,1500,1955292,158),
        (804,807,30,31,1200,1450,3986175,322),
        (805,810,32,33,1200,1450,3765741,304)]
    for x,z,l,h,g,j,margin,allowed in table:
        result = run(x*10**6,z*10**6,l*10**6,h*10**6,g*1000,j*1000)
        assert result == (margin,allowed+1)
        print((x,z,l,h,g,j),*result,flush=True)

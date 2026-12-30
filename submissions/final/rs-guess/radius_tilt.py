"""Initial L0 collision test in Radius.md, with historical variants."""
from math import comb
from pathlib import Path
import json

from radius_arithmetic import D, S, U, log, power, up
from radius_moments import minorants

import sys
k,n = 24838,12582912
m,N,top,target,count = ((66000,41000,377,28,800000) if "--split" in sys.argv
                        else (67322,61000,369,27,1410000))
if "--ladder" in sys.argv:
    m,N,top,target,count = 65000,30000,383,29,480000
if "--partition" in sys.argv:
    m,N,top,target,count = 64000,22000,389,30,295000
    assert (20*n)**10*14000000 < 2**77*(100*m)**10
if "--secant" in sys.argv:
    m,N,top,target,count = 63500,18000,392,30,270000
    assert (24*n)**10*2500000 < 2**77*(100*m)**10
    assert (20*n)**10*14000000 < 2**77*(100*m)**10
if "--mesh" in sys.argv:
    m,N,top,target,count = 63000,15000,395,31,180000
    assert (26*n)**10*1000000 < 2**77*(100*m)**10
    assert (20*n)**10*14000000 < 2**77*(100*m)**10
if "--step" in sys.argv:
    m,N,top,target,count = 62500,13000,398,32,120000
    for cutoff,denominator in [(20,13000000),(26,950000),(29,320000)]:
        assert (cutoff*n)**10*denominator < 2**77*(100*m)**10
Y = 10**10
P = 10**7
# Uniform comparison and the two endpoints of the atom bound.
assert m**10*2**77 > n**10
assert 1000*(k*N+m) < top*m*N
assert (top*n)**10*N < 2**77*(1000*m)**10
assert (target*n)**10*count < 2**77*(100*m)**10
quads = minorants(k,m,100).tolist()
beta = log(comb(m,k))//(m-k)


def prepare(term):
    wt,t,W,q,r,mode,pars = term
    assert wt>0 and 3<=t<=(13 if m in (62500,63000,63500,64000) else 12) and 2<=W<2**49 and 0<q<D and 0<r<D and mode==0
    F = log(1<<64,k+W)
    rank = -log(W,1<<64)
    ca = rank-F
    odds = log(r,D-r)
    cb = F+odds-beta
    # Upper bound on Pr[Bin(t,r/D) >= 2] at scale S.
    occupied = S - power(r,t-1)[0]*(D+(t-1)*r)//D
    cs = F+2*odds+log(q*S,(D-q)*occupied)+t*log(D-r,D)-2*beta
    assert 0<ca<cb and cs>0 and cs+cb+ca+3*beta<=160*U
    K = (t-1)*k
    fee = n*log(D-q,D)-rank*K+t*log(1,n*t+1)-up(160*U*m*comb(t,2),N)-280*U-8*U*t
    assert len(pars)==t-1 and all(len(row)==8 for row in pars)

    def evaluate(l,h,C):
        B = A = 0
        zero_l = zero_h = S
        for i in range(1,t+1):
            prior_l, prior_h = zero_l,zero_h
            zero_l = up(prior_l*(Y-l),Y)
            zero_h = prior_h*(Y-h)//Y
            low = max(0,(S-zero_l-up(i*l*prior_l,Y))*P//S)
            top = up((S-zero_h-i*h*prior_h//Y)*P,S)
            if i==t:
                price = cs*low*Y//h + beta*t*(S-prior_l)*P//S
                return wt*(m*(price+cb*B+ca*A)+fee*P)//(U*K)
            one = (S-zero_l)*P//S
            one_top = up((S-zero_h)*P,S)
            v = 0 if i==1 else up(top*h*prev*(Y+(i-1)*h),Y*Y*S)
            v1 = up(one_top*h*prior_l,Y*S)
            prev = prior_l
            B += clip(low,top,v,C,pars[i-1][:4])
            A += clip(one,one_top,v1,C,pars[i-1][4:])
    return evaluate


def clip(u,top,v,C,row):
    d,g,index,flip = row
    assert 0<=u<=top<=P and g>=0 and index==0 and flip in (0,1)
    z = max(0,(P-u if flip else top)-g*C//100000)
    sq = up(z*z,P)+flip*(2*top-P)
    if d<0:
        assert -d<=len(quads)
        c,b,h = quads[-d-1]
        return c+(b*u-h*(sq+up(v,10)))//100000
    if not d:
        return k*u//m
    d *= 10
    M = up(9*sq+u,10)-2*k*u//m+up(P*k*k,m*m)+up(9*v,100)
    return (2*u+2*(P*k//m)-d-up(M*P,d))//4


def constraint(l,h):
    # exp(x) <= (1-x/2^30)^(-2^30). Round up in every squaring.
    b = Y<<30
    e = up(S*b,b-3*(top*Y//1000-l))
    for _ in range(30):
        e = up(e*e,S)
    return target*P//100-up(P*h*e,Y*S)


def check(data):
    (w,zero,g),terms = data
    assert w>=0 and zero==0 and g>=0 and len(terms)==3
    trials = list(map(prepare,terms))
    def visit(l,h):
        C = constraint(l,h)
        value = w*(P*(m*Y-n*h)//(n*h))+g*C+sum(f(l,h,C) for f in trials)
        if value>0:
            return 1
        assert h>l+1,(l,h,value)
        mid = (l+h)//2
        return visit(l,mid)+visit(mid,h)
    print(visit(0,Y),len(terms))


tilt_file = {67322:"radius_tilt.json", 66000:"radius_split.json",
             65000:"radius_ladder_tilt.json", 64000:"radius_partition_tilt.json",
             62500:"radius_secant_tilt.json", 63000:"radius_secant_tilt.json", 63500:"radius_secant_tilt.json"}[m]

if __name__=="__main__":
    check(json.loads(Path(__file__).with_name(tilt_file).read_text()))

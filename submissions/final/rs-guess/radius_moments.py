"""Directed quadratic lower bounds for conditional clipping in Radius.md."""
import json
from fractions import Fraction
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path

import numpy as np

from radius_arithmetic import U, log, up

GRID = 10000
SCALE = 10**7


def upper_power(j,num,den):
    """Round SCALE (j/4)^(num/den) upward by integer comparisons."""
    target = j**num*SCALE**den
    lo,hi = 0,SCALE*j**7
    while hi-lo>1:
        mid = (lo+hi)//2
        if mid**den*4**num >= target:
            hi = mid
        else:
            lo = mid
    assert hi**den*4**num >= target
    return hi


def tail_table(k,m,eta,d):
    """Lower bounds for E min(L/m,k/m) on each closed grid interval."""
    top,bot = ((121,40),(299,50)) if eta==109 else ((3,1),(153,25))
    if eta==111: top,bot = (319,100),(582,100)
    if eta==110: top,bot = (311,100),(59,10)
    power = 9
    if eta==100:
        power,top,bot = 10,(369,100),(632,100)
    if (k,m,eta) in ((1556,5450,100),(24838,67200,100),(24838,69000,100),(24838,70000,100)):
        top,bot = (up(10000*k,m),1000),(up(10000*(m-k),m),1000)
    if (k,m,eta)==(24838,66000,100):
        top,bot = (377,100),(624,100)
    if (k,m,eta)==(24838,65000,100):
        top,bot = (383,100),(618,100)
    if (k,m,eta)==(24838,63500,100):
        top,bot = (392,100),(609,100)
    if (k,m,eta)==(24838,62500,100):
        top,bot = (398,100),(603,100)
    if (k,m,eta)==(24838,63000,100):
        top,bot = (395,100),(606,100)
    if (k,m,eta)==(24838,64000,100):
        top,bot = (389,100),(612,100)
    if eta==116:
        power,top,bot = 8,(296,100),(505,100)
    if eta==156:
        power,top,bot = 6,(151,100),(9,2)
    if eta==130:
        power,top,bot = 7,(178,100),(523,100)
    if eta==166:
        power,top,bot = 6,(126,100),(475,100)
    if eta==142:
        power,top,bot = 7,(up(700*k,m),100),(up(700*(m-k),m),100)
    if eta==Fraction(1000,6):
        power,top,bot = 6,(up(600*k,m),100),(up(600*(m-k),m),100)
    assert power*eta <= 1000
    assert power*k*top[1] <= m*top[0] and power*(m-k)*bot[1] <= m*bot[0]
    assert 4000*k*(m-k) > eta*m*m
    assert sum(Fraction(1,factorial(i)) for i in range(12)) > Fraction(271828,100000)
    assert sum(Fraction(2,(2*i+1)*3**(2*i+1)) for i in range(10)) > Fraction(693147,10**6)
    table = []
    for j in (5,6,7,8,10,12,16,20,28,40,60,80,120,200,400,800,2000,4000):
        # z = j/4, lambda = power ln z.
        L = 271828*power*693147*log(j,4)
        assert L > 0
        table.append((j,(j*d)**power*L,upper_power(j,*top)*10**11*U,
                      upper_power(j,*bot)*10**11*U))
    return power, table


def tail_rows(k,m,eta):
    d = GRID
    power,table = tail_table(k,m,eta,d)
    result = []
    for i in range(d):
        # Chord and the conditional second moment at both endpoints.
        bound = SCALE*k*i//(m*d)
        for x in (i,i+1):
            v = (m*x-k*d)**2 + up(eta.numerator*m*m*x*(d-x),1000*eta.denominator)
            val = (SCALE*(m*x+k*d)-isqrt(SCALE**2*v)-1)//(2*m*d)
            if x == i:
                first = val
            else:
                bound = max(bound,min(first,val))
        for j,den,top,bot in table:
            loss = up(top*(j*d-(j-4)*i)**power,den)
            excess = up(bot*(4*d+(j-4)*(i+1))**power,den)
            bound = max(bound,SCALE*k//m-loss,SCALE*i//d-excess)
        result.append(bound)
    return np.array(result,dtype=np.int64)


def shared_chords(k,m,eta,data):
    """Cover [0,1] once for every quadratic using exact chord tests.

    Each entry gives the right endpoint on a 20-bit grid and a common
    concave lower bound. The previous right endpoint is the new left.
    """
    d = 1 << 20
    power,table = tail_table(k,m,eta,d)
    intercepts = json.loads(Path(__file__).with_name("radius_intercepts.json").read_text())[str(m)]
    assert len(intercepts) == len(data)

    @lru_cache(None)
    def endpoints(x):
        v = (m*x-k*d)**2 + up(eta*m*m*x*(d-x),1000)
        bounds = [SCALE*k*x//(m*d),
                  (SCALE*(m*x+k*d)-isqrt(SCALE**2*v)-1)//(2*m*d)]
        for j,den,top,bot in table:
            bounds.append(SCALE*k//m-up(top*(j*d-(j-4)*x)**power,den))
            bounds.append(SCALE*x//d-up(bot*(4*d+(j-4)*x)**power,den))
        return bounds

    rows = []
    for c,(b,curvature) in zip(intercepts,data,strict=True):
        h = 1000*curvature
        assert type(c) is int and abs(c)<=6*SCALE and 0<=b<=10**6 and 0<h<=500000
        rows.append((c,b,h))

    @lru_cache(None)
    def values(x):
        return [d*d*c + 100*x*(b*d-h*x) for c,b,h in rows]

    def chord(l,r):
        left,right = values(l),values(r)
        lo,hi = max(left),max(right)
        factor = 100*(r-l)**2
        for i,(u,v) in enumerate(zip(endpoints(l),endpoints(r),strict=True)):
            U,V = u*d*d,v*d*d
            if U < lo or V < hi:
                continue
            for x,y,(_,_,h) in zip(left,right,rows,strict=True):
                a,b = U-x,V-y
                if max(0,factor*h-a-b)**2 > 4*a*b:
                    break
            else:
                return i
        return None

    pieces = []
    l = 0
    while l < d:
        lo,hi = l,d+1
        while hi-lo > 1:
            mid = (lo+hi)//2
            if chord(l,mid) is None:
                hi = mid
            else:
                lo = mid
        if lo == l:
            raise ValueError(f"No common clipping chord at {l}/{d} for m={m}")
        i = chord(l,lo)
        pieces.append((l,lo,endpoints(l)[i],endpoints(lo)[i],i))
        l = lo
    return np.array(rows,dtype=np.int64),pieces


def chord_minorants(k,m,eta,data):
    return shared_chords(k,m,eta,data)[0]


def minorants(k,m,eta):
    names = {Fraction(1000,6): "cclose", 142: "cclose", 100: "cclose", 111: "cclose", 116: "cclose", 110: "cclose", 107: "moments", 109: "forced", 130: "slopes0",
             156: "stride", 166: "slopes1"}
    data = json.loads(Path(__file__).with_name(f"radius_{names[eta]}.json").read_text())
    if (k,m,eta) in ((24838,69000,100),(1556,6000,142),(24838,70000,100),(1556,6100,142),(24838,67200,100),(1556,5880,142),(24838,64000,100),(1556,5600,142),(1556,5450,100)):
        return chord_minorants(k,m,eta,data)
    bounds = tail_rows(k,m,eta)
    if k==24838 and m in (62500,63000,63500) and eta==100:
        from radius_secant import improve
        improve(bounds,k,m,10,SCALE)
    x = np.arange(GRID+1,dtype=np.int64)
    rows = []
    for b,h in data:
        assert 0<=b<=10**6 and 0<h<=500
        # Coefficients in units 10^-5. Between neighboring endpoints
        # the quadratic exceeds its secant by at most 5/(4 GRID^2).
        values = (100*x*(b*GRID-1000*h*x)+GRID**2-1)//GRID**2
        c = int(np.min(bounds-np.maximum(values[:-1],values[1:])))-1
        assert abs(c)<=6*SCALE and 5*SCALE<=4*GRID**2
        rows.append((c,b,h*1000))
    return np.array(rows,dtype=np.int64)

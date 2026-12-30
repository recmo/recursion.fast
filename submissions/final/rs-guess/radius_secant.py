"""Directed two-tangent bounds on the expected clipped fraction."""
from functools import lru_cache
import numpy as np

P = 10**30

def up(x, d):
    return -(-x//d)


@lru_cache(None)
def exp_hi(x):
    """Upper bound on P exp(x/P) by (1 - x/(P b))^(-b)."""
    b = 1 << 44
    assert -64*P <= x <= 64*P
    y = up(P*P*b, P*b-x)
    for _ in range(44):
        y = up(y*y, P)
    return y


def parameters(a, power):
    # Floating point only proposes a pair of positive slopes.
    x = np.arange(201)/200
    best = np.ones_like(x)
    slopes = np.zeros_like(x, dtype=int)
    gaps = np.zeros_like(x, dtype=int)
    h = np.arange(1,321)[:,None]
    t = h/16
    u = 1-t/(-np.expm1(-t))
    for j in np.unique(np.rint(np.geomspace(1,320,85)).astype(int)):
        lam = j/8
        moment = (1+x*np.expm1(lam/power))**power
        val = (moment*np.exp(-lam*a-u)-1+u-lam*(x-a))/(lam*np.expm1(t))
        idx = val.argmin(axis=0)
        row = val[idx,np.arange(len(x))]
        keep = row < best
        best[keep] = row[keep]
        slopes[keep] = j
        gaps[keep] = idx[keep]+1
    return list(zip(slopes.tolist(),gaps.tolist()))


def improve(bounds, k, m, power, scale):
    grid = len(bounds)
    assert grid % 200 == 0
    for flip in (False,True):
        b = m-k if flip else k
        args = parameters(b/m,power)
        for i in range(grid):
            j,h = args[(200*i+100)//grid]
            if j == 0:
                continue
            assert 1 <= j <= 320 and 1 <= h <= 320
            lam,t = P*j//8, P*h//16
            r = P*P//exp_hi(-t)
            assert r>P
            u = P-up(r*t,r-P)
            z = exp_hi(up(lam,power))
            factor = exp_hi(-lam*b//m-u+1)
            lower = scale
            for x in (i,i+1):
                moment = up(factor*(P*grid+x*(z-P))**power,(P*grid)**power)
                numer = moment-P+u-lam*(x*m-b*grid)//(grid*m)
                assert numer>=0
                price = up(scale*P*numer,lam*(r-P))
                base = scale*k//m if flip else scale*x//grid
                lower = min(lower,base-price)
            index = grid-i-1 if flip else i
            bounds[index] = max(bounds[index],lower)

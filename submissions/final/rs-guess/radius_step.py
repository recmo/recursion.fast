"""Directed checks for auxiliary list bounds using slot-dependent priors."""
from array import array
import ctypes
from functools import lru_cache
import gzip
import json
from math import comb
from pathlib import Path
import subprocess
import tempfile

from radius_mesh import mesh, slope
from radius_lift import n, N, U, log, up

Q = 1 << 64
D = 10**8
S = 10**15
P = 10**7


def check(row, cases, native):
    gap, k, L, crossings = row
    m = k+gap
    assert 0 < k < m < n and L >= 1 and len(cases) <= 56
    cap = 49 + L*log(n*k,m*m)//U
    assert cap >= 48 and N > m and (n*(N*k+m))**L*N < 2**cap*(N*m*m)**L

    @lru_cache(None)
    def prices(r, theta, loss):
        return log(D-r,D), log(r,D-r), slope(k,gap,-log(D-r,r),theta,cases,loss)

    def prepare(wt, t, W, groups):
        assert wt > 0 and 3 <= t <= 3200 and 2 <= W < 2**49
        F = log(Q,k+W)
        rank = -log(W,Q)
        theta = (log(Q,W)-15*U)//49
        ca = rank-F
        empty = S
        i = 1
        for cnt,q,r,limit,loss in groups:
            assert cnt > 0 and 0 < q < S and 0 < r < D
            empty -= q*cnt*(2*i+cnt-1)//2
            i += cnt
        assert i == t and 0 < empty < S
        fee = n*log(empty,S)-rank*(t-1)*k+t*log(1,n*t+1)-(280+8*t)*U
        suffix = 0
        low, high, maxbeta, maxcb = 10**25, -10**25, 0, 0
        rows = []
        for cnt,q,r,limit,loss in reversed(groups):
            miss, odds, beta = prices(r,theta,loss)
            beta = min(beta,limit)
            cb = F+odds-beta-up(loss*U,k)
            assert min(cb,ca,beta) > 0
            last = F+log(q,empty)+suffix
            base = last+(cnt-1)*miss
            low,high = min(low,base), max(high,last)
            maxbeta,maxcb = max(maxbeta,beta), max(maxcb,cb)
            suffix += cnt*miss
            rows.append([cnt,base,miss,beta,cb])
        charge = max(0,high,high-low+maxbeta)+maxcb+ca
        fee -= up(charge*m*comb(t,2),N)
        return [wt,t,ca,fee,len(groups),*(x for group in reversed(rows) for x in group)]

    def noise(i):
        v = up(P**2*(m+8*k),4*m*L)
        if i >= 3:
            v = min(v,up(P**2*(i+12),4*i*L))
        return v

    c, trials, cells = 2, 0, 0
    for b,dual,terms in crossings:
        assert len(dual)==4 and min(dual)>=0 and c>0
        assert b>c or (b==0 and not terms and dual[-1]==0)
        t = max(c,b,*(term[1]-1 for term in terms))
        assert t <= 3200
        data = array('q',[m,k,c,b,t,len(terms),*dual])
        data.extend(map(noise,range(1,t+1)))
        for term in terms:
            data.extend(prepare(*term))
        count = ctypes.c_int64()
        error = native(*data.buffer_info(),ctypes.byref(count))
        assert not error,(gap,k,c,b,error)
        trials += len(terms)
        cells += count.value
        c = b
    assert not c
    print(gap,k,cap,trials,cells,flush=True)
    return cap,trials


def run(rows, cases):
    with tempfile.TemporaryDirectory() as work:
        lib = Path(work)/"step.so"
        source = Path(__file__).with_suffix('.cpp')
        subprocess.run(["g++", "-std=c++17", "-O3", "-shared", "-fPIC",
                        "-fsanitize=undefined", "-fsanitize-undefined-trap-on-error",
                        str(source), "-o", str(lib)], check=True)
        native = ctypes.CDLL(str(lib)).validate
        native.argtypes = [ctypes.c_void_p, ctypes.c_int64, ctypes.POINTER(ctypes.c_int64)]
        native.restype = ctypes.c_int64
        return [check(row,cases,native) for row in rows]


@lru_cache(None)
def steps():
    base = mesh()
    path = Path(__file__).with_suffix('.json.gz')
    with gzip.open(path, 'rt') as source:
        rows = json.load(source)
    checked = run(rows, base)
    assert len(rows) == 7 and sum(t for _,t in checked) == 1747
    return base + tuple((*row[:2],cap) for row,(cap,_) in zip(rows,checked,strict=True))


if __name__ == '__main__':
    cases = steps()
    for rate in (1, 2, 4, 8, 16):
        for loss in (0, 5000, 14000):
            print(rate,loss,*(10000*slope(24838,38162,-log(1000-rate,rate),
                                          48*U//49,cases[:limit],loss)//U
                              for limit in (56,63)))

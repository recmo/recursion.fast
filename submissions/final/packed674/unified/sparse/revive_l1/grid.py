"""Generate a Guess.Cover for one packed layer from its existing trial tuples.

Adapted from the rs-guess fit, check and generate scripts. The LP is only a
source of candidate weights. The exact cell inequalities and all raw trial
certificates are checked by Lean.
"""
import argparse
from fractions import Fraction as F
from math import ceil, comb
from pathlib import Path
import re
import sys

G, S = 1 << 30, 1 << 48


def lower(y, p, q):
    v = p-q
    for _ in range(48):
        y = y*y >> 100
        bit = y >= 1 << 101
        y >>= bit
        v = 2*v+bit
    return v


def trials(src, index, N):
    for line in src.read_text().splitlines():
        if not line.startswith(f"def test{index}_"):
            continue
        t = int(line.split('⟨')[1].split(',')[0])
        rows = [tuple(map(int, x.split(','))) for x in re.findall(r'⟨([0-9,]+)⟩', line)]
        A, B, V, X, U = [lower(*r) for r in rows[4:]]
        if t <= N and rows[0][0] >= 16*(rows[0][1]+1):
            yield t, A, B, V, max(A,V,3*A+B-V), X, U, line


def score(j, pre, test):
    w, (t,a,b,v,*_) = test
    y = G-j
    f = y**(t-3)
    den = G**t
    p0, p1 = f*y**3, f*t*j*y*y
    p2, p3 = f*comb(t,2)*j*j*y, f*comb(t,3)*j**3
    pair = v*(den-p0-p1) + (3*S//2)*(den-p0-p1-p2) + S*(den-p0-p1-p2-p3)
    star = a*(t*j*(den//G)-p1-2*p2) + b*(den-p0-p1-p2) + v*p2
    return w*(max(pair,star) if pre else pair)//den


def solve(src, index, n, k, m, N, e, *, max_t=None, min_slack=0, factors=(.83,.6,.35,.92)):
    import numpy as np
    from scipy.optimize import linprog
    raw = list(trials(src,index,min(N, max_t or N)))
    d = k-1
    used = set()

    def fit(lo,hi):
        p = np.r_[np.linspace(0,hi/G,250),np.linspace(lo/G,1,250),np.geomspace(1e-6,hi/G,100)]
        pre = np.zeros_like(p,dtype=bool)
        pre[250:500] = True
        cols = [np.ones_like(p),pre*p,p*p,pre]
        costs = [1,k/n,(d+(m-d)/N)/n,1]
        y = 1-p
        for t,a,b,v,K,lx,lu,_ in raw:
            p0,p1,p2 = y**t,t*p*y**(t-1),comb(t,2)*p*p*y**(t-2)
            pair = v/S*(1-p0-p1) + 1.5*(1-p0-p1-p2) + 1-p0-p1-p2-comb(t,3)*p**3*y**(t-3)
            star = a/S*(t*p-p1-2*p2) + b/S*(1-p0-p1-p2) + v/S*p2
            cols.append(np.where(pre,np.maximum(pair,star),pair))
            costs.append((264-lu/S*n-lx/S*(t-1)*k+K/S*(t*k*e/1e6+m*comb(t,2)/N))/n)
        res = linprog(costs,-np.array(cols).T,-p,bounds=[(None,None),(None,0)]+[(0,None)]*(len(cols)-2))
        if not res.success:
            raise ValueError(res.message)
        return res.fun*n, res.x

    def candidate(lo,hi,x,factor):
        H,B,J = (round(v*S*factor) for v in x[1:4])
        terms = [(round(w*S*factor),row) for w,row in zip(x[4:],raw,strict=True) if round(w*S*factor)>0]
        if H>0 or B<0 or J<0 or not terms:
            return
        charge = 0
        entries = []
        for w,(t,a,b,v,K,lx,lu,line) in terms:
            fee = ceil(K*(F(t*k*e,1000000)+F(m*comb(t,2),N)))
            cost = fee-lu*n-lx*(t-1)*k
            charge += w*(264*S+cost)
            name = line.split()[1]
            entries.append(f'⟨{name},{fee},{t},{w},{a},{b},{v},{cost}⟩')
        D = (m*S*S-J*n*S-H*k*S-B*S*(d+F(m-d,N))-charge)//n
        if D < 0:
            return

        def cells(pre,j,end):
            result = []
            while j<end:
                total = sum(score(j,pre,test) for test in terms)
                h = (D+J*S*pre+B*S*j*j//(G*G)+total)//((S-H*pre)*(S//G))
                if h<=j or len(result)>1250:
                    return
                j = min(h,end)
                result.append(j)
            return result
        inside = cells(True,lo,G)
        if inside is None:
            return
        outside = cells(False,0,hi)
        if outside is None:
            return
        used.update(row[-1] for w,row in terms)
        return f'⟨{D},{J},{H},{B},{lo},{hi},[{",".join(entries)}],{inside},{outside}⟩'

    def split(lo,hi):
        cost,x = fit(lo,hi)
        if cost<m-min_slack:
            for prop in factors:
                band = candidate(lo,hi,x,1+prop*(m/cost-1))
                if band:
                    print('pass',lo,hi,round(cost),len(band),file=sys.stderr,flush=True)
                    return [band]
        if hi-lo<2:
            raise ValueError((lo,hi,cost))
        mid = (lo+hi)//2
        return split(lo,mid)+split(mid,hi)

    bands = split(0,G)
    if len(bands)>64:
        raise ValueError(f"{len(bands)} bands exceeds 64")
    print("import RS130Dual")
    ns = f"Lvm6.Balanced.Adaptive.DensePrefix.Guess.L{index}"
    print(f"namespace {ns}")
    print("set_option maxHeartbeats 10000000\nset_option maxRecDepth 16384")
    print("set_option exponentiation.threshold 32768\nnoncomputable section")
    print(*sorted(used),sep="\n")
    print(f"def layer : Layer := ⟨{n},{d},{m},{N},{e}⟩")
    print(f"def widthCap : Nat := {n}")
    for i,band in enumerate(bands):
        print(f"def band{i} : RawBand := {band}")
    print("def rows := ["+",".join(f"band{i}" for i in range(len(bands)))+"]")
    print("theorem covered : bandsOK rows = true := by decide +kernel")
    print("theorem checked : rows.all (fun b => b.check layer widthCap) = true := by decide +kernel")
    print("def certifiedCover := layerCover layer widthCap rows covered checked")
    print(f"end\nend {ns}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path)
    parser.add_argument("params", nargs=6, type=int, metavar="INT", help="index n k m N e")
    parser.add_argument("--max-t",type=int)
    parser.add_argument("--min-slack",type=float,default=0)
    parser.add_argument("--factors",type=float,nargs="+",default=(.83,.6,.35,.92))
    args = parser.parse_args()
    solve(args.src,*args.params,max_t=args.max_t,min_slack=args.min_slack,factors=args.factors)

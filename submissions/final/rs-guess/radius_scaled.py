"""Integer replay of the polynomial site score in RadiusScaled.md."""
from functools import lru_cache, partial
import json
from math import isqrt
from pathlib import Path
from typing import NamedTuple

from radius_lift import (D as M, GRID, STEP, U as S, check, collect_prices,
                         debit_table, late_slopes, lower_power, reprice, slope, up)


class Point(NamedTuple):
    prev: int
    upper_prev: int
    power: int
    upper_power: int
    hit: int
    upper_hit: int
    marks: int
    upper_marks: int
    prior_hit: int


@lru_cache(None)
def power_base(z):
    return M*(M-z)**64//M**64


def block_power(n,z):
    """Two floors, with an error at most n//64+1 in units of M."""
    assert n>=0 and 0<=z<=M
    q,r = divmod(n,64)
    return M*power_base(z)**q*(M-z)**r//M**(q+r)


@lru_cache(None)
def endpoint(t, z, blocks=False):
    """The previous power has scale M, the current one M², the hits M³."""
    assert 0 <= z <= M and 0 <= t <= 32768
    if t < 2:
        return Point(*(0,)*9)
    n = t-1
    if blocks:
        a = block_power(n-1,z)
        A = min(M, a+(n-1)//64+1)
    else:
        a = lower_power(n-1,z)
        A = min(M, a+n-1)
    p, P = a*(M-z), A*(M-z)
    return Point(a, A, p, P, M**3-(M+n*z)*P, M**3-(M+n*z)*p,
                 (t*z-2*M)*M**2+(2*M+(n-1)*z)*p,
                 (t*z-2*M)*M**2+(2*M+(n-1)*z)*P,
                 M**3-M*(M+(n-1)*z)*a)


class Errors(NamedTuple):
    hit: int
    marks: int
    neg_marks: int
    weighted: int
    neg_weighted: int


@lru_cache(None)
def errors(t, l, h, blocks=False):
    """Signed upper bounds on chord errors divided formally by θ(1−θ)."""
    if t < 2:
        return Errors(0,0,0,0,0)
    a, b = endpoint(t,l,blocks), endpoint(t,h,blocks)
    n, d = t-1, h-l
    dp, dP = a.power-b.upper_power, a.upper_power-b.power
    U = n*d*a.upper_prev-dp
    V = max(0,dp-n*d*b.upper_prev)
    A = n*d*dP-(M+n*l)*V
    B = (M+n*h)*U-n*d*dp
    return Errors(A, (2*M+(n-1)*h)*U-(n-1)*d*dp,
                  (n-1)*d*dP-(2*M+(n-1)*l)*V,
                  max(l*A,h*A)+d*(b.upper_hit-a.hit),
                  max(l*B,h*B)+d*(a.upper_hit-b.hit))


def ranges(c,b,trials,l,h,L,blocks=False):
    table = debit_table(L)
    step = STEP*M**2
    i = max(0,endpoint(c,l,blocks).hit-endpoint(c,h,blocks).prior_hit)//step
    j = up(endpoint(c,h,blocks).upper_hit, step)
    assert 0 <= i <= j <= GRID
    s = slope(table,i,j)
    early = (s,S*table[i]+s*i*STEP)
    late = []
    for t,*_ in trials:
        idx = up(max(0,endpoint(t,h,blocks).prior_hit-endpoint(b,l,blocks).hit),step) if t>b else 0
        assert idx <= GRID
        late.append(late_slopes(L)[idx])
    return early,late


def crossing_weight(c,b):
    """Round toward a larger debit, using E h_c ≤ a."""
    assert 2 <= c < b
    d = b-c
    return d*S - (d-1)*(b+2*c-2)*S//(3*(b+c-1))


def comparison(c,b,cash,trials,prices,m,n,L,l,h,interpolate=False):
    early,late = ranges(c,b,trials,l,h,L,interpolate)
    weight = crossing_weight(c,b) if interpolate and trials else None
    base,wc,wb,mc,mb,weighted = collect_prices(c,b,cash,trials,early,late,pair_weight=weight)
    if interpolate:
        assert min(wc,wb,mc,-mb) >= 0
    p,y,H,B = prices
    wc += H*S**2
    wb += B*S**2
    ec,eb = errors(c,l,h,interpolate),errors(b,l,h,interpolate)
    W = (y*S**2*(h-l)**2*M**2 + wc*ec.weighted + wb*eb.neg_weighted
         + abs(mc)*(ec.marks if mc>=0 else ec.neg_marks)*M + abs(mb)*(eb.marks if mb>=0 else eb.neg_marks)*M)
    for t,r,v in weighted:
        err = errors(t,l,h,interpolate)
        W += (r*err.hit+v*err.marks)*M

    def lower(z):
        a,bp = endpoint(c,z,interpolate),endpoint(b,z,interpolate)
        total = (base*z*M**2 + y*S**2*z*z*M**2 + p*S**2*(m*M**4//n-z*M**3)
                 + wc*z*a.hit - wb*z*bp.upper_hit
                 + mc*(a.marks if mc>=0 else a.upper_marks)*M + mb*(bp.marks if mb>=0 else bp.upper_marks)*M)
        for t,r,v in weighted:
            g = endpoint(t,z,interpolate)
            total += (r*g.hit+v*g.marks)*M
        return total

    return lower(l), lower(h), W


def strict_chord(left,right,error):
    """Same truncated differences as PairCheck.margins."""
    a,b = max(0,left),max(0,right)
    return max(0,error-a-b)**2 < 4*a*b


def intervals(passes,stop):
    """Suggest cuts locally. Every emitted interval must pass independently."""
    l,width = 0,max(1,stop//128)
    while l < stop:
        h = min(stop,l+width)
        while not passes(l,h):
            if h == l+1:
                raise ValueError(f"uncovered unit interval at {l}")
            h = (l+h)//2
        hi = h
        while h < stop:
            hi = min(stop,l+2*(h-l))
            if not passes(l,hi):
                break
            h = hi
        for _ in range(4):
            if hi-h <= 1:
                break
            mid = (h+hi)//2
            if passes(l,mid):
                h = mid
            else:
                hi = mid
        yield l,h
        l,width = h,h-l


def block_test(c,b,terms,prices,k,m,n,L,record=None,*,interpolate=False,catalog=None,adaptive=False):
    debit = isqrt(up(M*M,L))+1
    assert L*debit*debit >= M*M
    _,y,H,B = prices
    weight = crossing_weight(c,b) if interpolate and terms else None
    cash,trials = reprice(c,b,terms,k,m,debit,-debit_table(L)[0],B-y-H,pair_weight=weight)

    if catalog is not None:
        catalog.append((L,c,b,prices,k,m,n,debit,terms))

    if adaptive:
        def passes(l,h):
            return strict_chord(*comparison(c,b,cash,trials,prices,m,n,L,l,h,interpolate))
        count = 0
        for l,h in intervals(passes,M):
            if record is not None:
                record(l,h,c,b,trials)
            count += 1
        return count

    def visit(l,h):
        left,right,W = comparison(c,b,cash,trials,prices,m,n,L,l,h,interpolate)
        if 4*min(left,right)>max(0,W):
            if record is not None:
                record(l,h,c,b,trials)
            return 1
        assert h>l+1, (k,c,b,l,h)
        mid = (l+h)//2
        return visit(l,mid)+visit(mid,h)

    return visit(0,M)


def replay(on_cell=None, *, interpolate=False, catalog=None, adaptive=False):
    cells = []
    distinct = set()
    points = set()
    total = 0
    crossings = -1
    end = M

    def record(l,h,c,b,trials):
        nonlocal total,crossings,end
        if on_cell is not None:
            on_cell(l,h,c,b,trials)
        if l == 0:
            assert end == M
            crossings += 1
            end = 0
        assert end == l
        end = h
        cells.append((l,h,crossings,0))
        lengths = {t for t in (c,b,*(t for t,*_ in trials)) if t>=2}
        total += len(lengths)
        distinct.update((l,h,t) for t in lengths)
        points.update((z,t) for t in lengths for z in (l,h))

    checker = partial(block_test,interpolate=interpolate,catalog=catalog,adaptive=adaptive)
    for layer,n in enumerate((12582912,6029312)):
        cases = []
        start = len(cells)
        rows = json.loads(Path(__file__).with_name(f"radius_blocks{layer}.json").read_text())
        if interpolate:
            updated = json.loads(Path(__file__).with_name(f"radius_crossing{layer}.json").read_text())
            for before,after in zip(rows,updated,strict=True):
                assert before[:3] == after[:3]
                def pool(row):
                    return {(t,f) for _,mix,*_ in row[3] for t,f,_ in mix}
                assert pool(after) <= pool(before)
            rows = updated
        count = 0
        for row in rows:
            cap,num = check(row,cases,True,n,blocks=True,record=record,block_checker=checker,
                            first=2 if interpolate else 1)
            count += num
            cases.append((*row[:2],cap))
        assert count == ((334,124) if interpolate else (485,157))[layer]
        print("layer",layer,"accepted cells",len(cells)-start,"trials",count)
    assert end == M and crossings+1 == (326 if interpolate else 503)
    print("cells",len(cells),"distinct intervals",len({c[:2] for c in cells}))
    if not adaptive:
        from radius_cover import cover_rows
        term,nodes = cover_rows(cells,crossings+1,M)
        print("nodes",nodes,"tree bytes",len(term))
    print("lengths",total,"distinct",len(distinct),"powers",len(points))
    return cells


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--crossing",action="store_true",help="interpolate in the number of pairs")
    parser.add_argument("--adaptive",action="store_true",help="choose separate cuts per crossing using both margins")
    parser.add_argument("--cover-lean",action="store_true",help="verify the joint coverage identity")
    args = parser.parse_args()
    if args.adaptive and args.cover_lean:
        parser.error("adaptive covers use radius_local.py --wide --pair-rows")
    cells = replay(interpolate=args.crossing,adaptive=args.adaptive)
    if args.cover_lean:
        import numpy as np
        from radius_cover import check_cover
        check_cover(np.array(cells,dtype=np.int64),cells[-1][2]+1,M)

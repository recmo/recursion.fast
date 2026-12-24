"""Joint rate and draw sensitivity for the five #1053 commitments."""
from dataclasses import dataclass
from functools import cache
from itertools import product
from math import ceil, log2
import argparse

from canopy import (BATCH, Cost, DEN, FIXED, Model, RATE, RATIOS, SCHEDULE,
                    pages, path, ticket, touched, fs)
from first_eligible import expected, layer
from nine_pmf import work_law
from schedule_screen import POOL_CAP


@dataclass(frozen=True)
class Option:
    name: str
    size: float     # terminal wire delta or inner trace delta
    seconds: float  # secure fixed delta
    calls: float    # outer verifier delta
    prob: int = 0


@cache
def p95(probs):
    # The capped ticket can repeat. For two equal geometric waiting times
    # their sum has a negative-binomial survival function. Convolve with
    # the third by conditioning on the two fast searches.
    limit = POOL_CAP
    if probs.count(limit) < 2:
        return work_law((0,0,0),batch=BATCH,tickets=[t/DEN for t in probs])[2](.95)/RATE
    r = (1-limit/DEN)**BATCH
    s = (1-min(probs)/DEN)**BATCH
    # Three sequential phases, with identical first and second probabilities.
    a,b,c = 1.,0.,0.
    for k in range(1,100000):
        a,b,c = a*r,b*r+a*(1-r),c*s+b*(1-r)
        if a+b+c <= .05:
            return k*BATCH/RATE
    raise ValueError('slow search')


@cache
def binary(n,q):
    return float(expected(n,q,[1]*(n-1).bit_length()))


def terminal_cuts(model,n,q):
    # Equal power-of-two bottom blocks under a possibly ragged top heap.
    for d in range(1,19):
        roots = n>>d
        if roots <= q:
            break
        k = (roots-1).bit_length()
        siblings = binary(n,q)-binary(roots,q)
        lower = Cost(32*siblings,0,n-roots,
                     siblings+touched(n,q)-touched(roots,q))
        yield lower+fs(touched(roots,q)+1+2*k,2*k+4)+model.close(k,1,True)


def terminal(i,models,elasticity,exponent):
    n0,m0,_,q0 = SCHEDULE[i]
    for g in ((16,20,24,28,30,31,32),(16,20,24,28,30,31,32),(8,10,12,14,16))[i]:
        n = g<<18
        m = ceil(m0*(n/n0)**exponent)
        for q in range(q0-1,(22,16,10)[i]+1):
            t = ticket(i,n,m,q)
            if t*(1<<29) < DEN:
                continue
            scale = (n/n0-1)*elasticity
            time = scale*(6.2147,3.4799,1.01266)[i]*RATIOS['secure_final']
            width = (256,256,240)[i] if q>=q0 else (192,256,240)[i]
            delta = (q-q0)*width-float(layer(i,n0,q0))
            old = binary(n0,q0)+2*q0-1
            query = q-old
            name = f'{g}/{q}'
            yield Option(name,delta+float(layer(i,n,q)),time,
                         query+binary(n,q)+touched(n,q)-1,t)
            for model in models:
                for cut in terminal_cuts(model,n,q):
                    yield Option(name+'C',delta+cut.wire,
                                 time+(cut.hashes-n+1)/RATE,query+cut.checks,t)
            if t == POOL_CAP:
                break


def intermediate(i,models,elasticity,exponent):
    h0,q0,width,k = ((22,27,1552,14),(20,20,512,9))[i]
    orig = path(h0,q0,h0-6,True)
    for h in (h0-4,h0-2,h0,h0+2):
        # Hold effective draw bits fixed. Rate exponents vary with domain.
        # At exponent 0 use unchanged absolute agreement as for the outer.
        gain = .5*(h0-k)+(h-h0)*(1-exponent)
        if gain<=0:
            continue
        q = ceil(q0*.5*(h0-k)/gain)
        p = path(h,q,h-6,True)
        rows = (q-q0)*(width+40)
        seconds = elasticity*((2**h-2**h0)*ceil((width+33)/136)+p.hashes-orig.hashes)/RATE
        name = f'{h}/{q}'
        yield Option(name,rows+p.trace-orig.trace,seconds,0)
        for model in models:
            for c in model.cuts(h,q,2,True):
                yield Option(name+'C',rows+c.trace-orig.trace,
                             seconds+(c.hashes-p.hashes)/RATE,0)


def frontier(items):
    result = []
    for x in sorted(items,key=lambda o:o.size):
        if not any(y.seconds<=x.seconds and y.calls<=x.calls and y.prob>=x.prob
                   for y in result):
            result.append(x)
    return result


def compare(opts):
    # Matched domain and draws. Always compare with its own Merkle control.
    base = {o.name:o for o in opts if not o.name.endswith('C')}
    cuts = [(o,base[o.name[:-1]]) for o in opts if o.name.endswith('C')]
    return (len(cuts), min(o.size-b.size for o,b in cuts),
            min(o.seconds-b.seconds for o,b in cuts),
            min(o.calls-b.calls for o,b in cuts))


def run(elasticity,exponent,inner_exp,us):
    outer = [Model(kind,False,verify=v) for kind in ('WHIR','BEEP') for v in (0,128)]
    inner = [Model(kind,True,service=v) for kind in ('WHIR','BEEP') for v in (0,50000)]
    groups = [list(terminal(i,outer,elasticity,exponent)) for i in range(3)]
    groups += [list(intermediate(i,inner,elasticity,inner_exp)) for i in range(2)]
    for name,g in zip(('L0','L1','L2','J0','J1'),groups):
        print('%s %d matched cuts, minimum deltas %+.1f B %+.5f s %+.1f calls' %
              (name,*compare(g)))
    fronts = [frontier(g) for g in groups]
    print('front sizes',list(map(len,fronts)))
    pairs = frontier(Option(x.name+' '+y.name,
                            272*(ceil(pages(ceil(278999+x.size+y.size))/16)-12),
                            x.seconds+y.seconds,0) for x,y in product(*fronts[3:]))
    winners = {}
    for a,b,c in product(*fronts[:3]):
        verify = (37.51864+us*(a.calls+b.calls+c.calls)/1000)*RATIOS['verifier']
        if verify > 64:
            continue
        cost = FIXED+a.seconds+b.seconds+c.seconds+p95((a.prob,b.prob,c.prob))
        for pair in pairs:
            sec = cost+pair.seconds
            if sec>20:
                continue
            size = 40134.213317+a.size+b.size+c.size+pair.size
            row = (round(size,2),round(sec,4),round(verify,4),a.name,b.name,c.name,pair.name)
            key = a.name.split('/')[0]
            winners[key] = min(winners.get(key,row),row)
    for key in sorted(winners):
        print(*winners[key])


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--elasticity',type=float,default=.5)
    p.add_argument('--exponent',type=float,default=0)
    p.add_argument('--inner-exp',type=float,default=.5)
    p.add_argument('--us',type=float,default=5)
    run(**vars(p.parse_args()))

"""Exact opening costs and nonce allocation for the shortened terminal.

This is a search model. A proposed list bound, collision budget or ticket
threshold still needs its Lean certificate before it can enter the verifier.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, exp, expm1, log, log1p
from typing import NamedTuple

R = 1 << 40
U = 1 << 64
Q = U * U
UNIT = 1895 << 53
K = (24838, 1556, 101)
ROWS = (224, 256, 240)


def width(i, left):
    if i == 0 and left < 3:
        return 29
    return 30 if left < (6, 3, 2)[i] else 31


@cache
def paths(i, n, draws, scale=R, *, counts=False):
    """Mean sibling bytes, counting a shared sibling once even for repeated positions."""
    assert 0 < n <= scale and draws > 0
    h = (n-1).bit_length()
    deep = 2*n - (1 << h)
    den = scale**draws

    def boundary(p):
        return (p*scale+n-1)//n

    def active(m):
        return den - (scale-m)**draws

    def run(start, size, count):
        # Each contiguous block has floor(size*scale/n) or one more draws.
        small = size*scale//n
        large_count = boundary(start+size*count) - boundary(start) - small*count
        return (count-large_count)*active(small) + large_count*active(small+1)

    siblings = []
    parents = den
    for depth in range(1, h+1):
        block = 1 << (h-depth)
        full, extra = divmod(deep, block)
        live = run(0, block, full)
        if block > 1:
            half = block//2
            start = deep
            if extra:
                start += (block-extra)//2
                live += active(boundary(start)-boundary(full*block))
            live += run(start, half, (n-start)//half)
        else:
            # At the last depth the other parents are shallow leaves.
            parents -= run(deep, 1, n-deep)
        siblings.append(F(2*parents-live, den))
        parents = live
    ordered = tuple(reversed(siblings))
    return ordered if counts else sum(c*width(i,r) for r,c in enumerate(ordered))


def charge(i, agreement, draws):
    """Minimum short-label charge in units of 2^-139 at the fixed depths."""
    a = agreement + 20
    return max(ceil(F((1895 << 238)*((a+(1<<r))**draws-a**draws),
                      (1 << (8*width(i,r)))*a**draws)) for r in range((6,3,2)[i]))


# Keep the reference split (1841,54) as a conservative common ceiling.
MAX_TICKET = ((54 << 93)-4440)//(33 << 51)


def ticket(n, draws, agreement, slack):
    mass = (agreement+20+slack)*ceil(F(R,n))
    return min(MAX_TICKET, (1895 << (64+40*draws-139))//mass**draws)


def reserve(k, bits, g, cuts, extra=0):
    """Ratio of four-probe charge to reserve. Values above one fail."""
    assert extra >= 0 and len(cuts) == 4
    b = 1 << bits
    v = F(1,Q**2)
    for j,c in enumerate(cuts):
        t = (c+2)*Q
        v += F(Q**2*(Q**2-1)*(Q**2-2)*b**3*(k+3-j)**(6+extra+j),
               t*(t-1)*(t-2*Q)*Q**(6+extra+j))*F(Q,g)**j
    return v*Q/g


@cache
def probes(k, bits, extra=0):
    assert extra >= 0
    # Approximate continuous optimum for each seed. The exact inequality
    # decides feasibility, including the small-cut rounding corrections.
    def at(g):
        a = [(2.**(3*bits)*(k+3-j)**(6+extra+j)/(Q**(2+extra)*g**(j+1)))**.25
             for j in range(4)]
        return 4*g + sum(a)**(4/3), a

    lo, hi = 1, 2
    while at(2*hi)[0] < at(hi)[0]:
        hi *= 2
    hi *= 2
    while hi-lo > 12:
        x,y = (2*lo+hi)//3,(lo+2*hi)//3
        if at(x)[0] < at(y)[0]:
            hi = y
        else:
            lo = x
    best = None
    for g in range(lo,hi+1):
        _,a = at(g)
        cuts = [max(1,round(z*sum(a)**(1/3))-2) for z in a]
        def adjacent(direction):
            return [(reserve(k,bits,g,c,extra),c) for j in range(4)
                    if cuts[j]+direction > 0
                    for c in [cuts[:j]+[cuts[j]+direction]+cuts[j+1:]]]
        while reserve(k,bits,g,cuts,extra)>1:
            _, cuts = min(adjacent(1))
        while True:
            charge, other = min(adjacent(-1), default=(2,[]))
            if charge>1:
                break
            cuts = other
        candidate = (4*g+sum(cuts)+8,g,tuple(cuts))
        best = candidate if best is None else min(best,candidate)
    return best[1:]


class Layer(NamedTuple):
    n: int
    draws: int
    agreement: int
    bits: int
    slack: int
    seed: int
    cuts: tuple

    def thresholds(self, i, extra=0):
        g = self.seed
        prices = [g] + [c+2+(g if j<3 else 0) for j,c in enumerate(self.cuts)]
        if i == 0:
            prices.insert(1,4)
        if i < 2:
            prices.append(9+extra+self.draws)
        return [UNIT//p for p in prices]+[ticket(self.n,self.draws,self.agreement,self.slack)]


BASE = (Layer(1<<23,16,100068,65,658,6889,(1395,2955,6261,13265)),
        Layer(1<<23,11,12000,66,49,128,(9,26,81,257)),
        Layer(12<<18,9,1000,70,21,11,(2,4,10,28)))


def wire_thresholds(layers, extras=(0, 0, 0)):
    ts = [t for i,l in enumerate(layers) for t in l.thresholds(i, extras[i])]
    # The next root and its seed precede the current ticket. The switch
    # challenge follows the opened rows, at the start of the next block.
    ts[6], ts[8] = ts[8], ts[6]
    ts[13], ts[15] = ts[15], ts[13]
    return ts


def allocate(ts, *, swaps=()):
    # Keep every nonce in one of the two L0 suffixes. Field 14 trades
    # places with field 4 in the extractor's stream order.
    order = list(range(21))
    order[4],order[14] = order[14],order[4]
    for a,b in swaps:
        order[a],order[b] = order[b],order[a]
    bits = [1]*21
    for indices,budget in [(order[:13],256),(order[13:],128)]:
        for _ in range(budget-len(indices)):
            j = min(indices,key=lambda j:ts[j]<<bits[j])
            bits[j] += 1
    return bits


@dataclass(frozen=True)
class Model:
    layers: tuple

    def metrics(self):
        ts = wire_thresholds(self.layers)
        if min(ts) <= 0:
            raise ValueError('zero ticket threshold')
        bits = allocate(ts)
        fixed = 18936+sum(w*(x.draws-b.draws) for x,b,w in zip(self.layers,BASE,ROWS))
        size = fixed+sum(paths(i,l.n,l.draws) for i,l in enumerate(self.layers))
        trials = sum(F(U,t) for t in ts)
        # Exponential union bound and ideal independent geometric trial variance.
        miss = sum(exp(-(t<<b)/U) for t,b in zip(ts,bits))
        variance = sum(F(U*(U-t),t*t) for t in ts)
        return size,sum(l.n for l in self.layers),trials,variance,miss,bits


def replay_budget(ts, risk=.01):
    """Chernoff upper estimate of a trial quantile for independent searches.

    For a geometric wait on {1,2,...}, E exp(sX) = p/(p+expm1(-s)).
    Minimize (log M(s) - log risk)/s on the common finite domain.
    Floating point, for ranking only. Nonce exhaustion is priced separately.
    """
    if not ts or not 0 < risk < 1 or not all(0 < t <= U for t in ts):
        raise ValueError('invalid thresholds or tail probability')
    if min(ts) == U:
        return len(ts)
    ps = [t/U for t in ts]
    lo,hi = 0., -log1p(-min(.99,min(ps)))
    best = float('inf')
    for _ in range(48):
        s = (lo+hi)/2
        delta = expm1(-s)
        if min(ps)+delta <= 0:
            hi = s
            continue
        value = (-log(risk)-sum(log1p(delta/p) for p in ps))/s
        best = min(best,value)
        if sum(exp(-s)/(p+delta) for p in ps) < value:
            lo = s
        else:
            hi = s
    return ceil(best)


# Per-leaf seconds from the three domain+prepare, CRT+leaves and upper
# node timings of the local AVX2 signed joint run. Linear extrapolation.
COMMIT = (13.572553949/15204352, 2.168841503/3801088, .907463483/2752512)


def frontier(options, *, timed=False):
    keep = []
    for layers in product(*options):
        model = Model(layers)
        size,n,trials,var,miss,_ = model.metrics()
        if timed:
            seconds = sum(l.n*c for l,c in zip(layers,COMMIT))
            score = (size,seconds,trials,replay_budget(wire_thresholds(layers)))
        else:
            score = (size,n,trials,var)
        if miss > 2**-40 or any(all(a<=b for a,b in zip(row,score)) for row,_ in keep):
            continue
        keep = [(row,m) for row,m in keep if not all(a<=b for a,b in zip(score,row))]
        keep.append((score,model))
    return sorted(keep, key=lambda x:x[0])


def search(covers, *, timed=False):
    options = [[x] for x in BASE]
    for cover in covers:
        i,n,m,b = (cover[key] for key in ('layer','n','m','bits'))
        g,c = probes(K[i],b)
        for q in ((15,16),(11,12),(8,9))[i]:
            if charge(i,m,q)<=1841:
                options[i].append(Layer(n,q,m,b,0,g,c))
    return frontier(options,timed=timed)


if __name__ == '__main__':
    import sys,json
    from pathlib import Path
    if sys.argv[1:2] == ['--timed']:
        covers = [json.loads(Path(p).read_text()) for p in sys.argv[2:]]
        for (size,seconds,trials,tail),model in search(covers,timed=True):
            print(' '.join(f'{l.n}/{l.draws}/{l.agreement}/{l.bits}' for l in model.layers),
                  f'{float(size):.2f} B, {seconds:.3f} commitment s, '
                  f'{float(trials)/1e6:.3f} M mean, {tail/1e6:.3f} M p99 upper estimate')
        sys.exit()
    if len(sys.argv)>1:
        for (size,n,trials,var),model in search([json.loads(Path(p).read_text()) for p in sys.argv[1:]]):
            print(' '.join(f'{l.n}/{l.draws}/{l.agreement}/{l.bits}' for l in model.layers),
                  f'{float(size):.2f} B, {n} leaves, {float(trials)/1e6:.3f} M trials, '
                  f'{float(var)**.5/1e6:.3f} M stddev')
        sys.exit()
    for i,l in enumerate(BASE):
        print(i, 'mean siblings',float(paths(i,l.n,l.draws)),
              'ticket',ticket(*l[:3],l.slack),'probe plan',probes(K[i],l.bits))
    cost = Model(BASE).metrics()
    print('mean bytes, leaves, trials, trial variance, exhaustion bound, bits')
    print(*(float(x) for x in cost[:-1]),cost[-1])

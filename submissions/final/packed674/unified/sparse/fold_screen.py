"""Screen three-stage balanced folds against the 17/11/9 development profile.

The row and transcript costs are integer identities under the stated layout.
Alternative dimensions reuse the compact trial cells in a numerical screen.
See FoldScreen.md for the open proof obligations and timing assumptions.
"""
import argparse
from functools import lru_cache
from itertools import product
from pathlib import Path

import schedule_screen as s
from eleven_domain import NEW, RETAINED, SCHEDULE
from first_eligible import layer

REFERENCE = (4,4,4)
DOMAINS = tuple(n for n,_,_,_ in SCHEDULE)
# The benchmark runs 20 seconds per request. Leave 40 local seconds before
# the search for both streams, with rough per-trial costs from local runs.
RATES = ((.021,62e-9),(.035,55e-9))
WORK_CAP = min((20/ratio-40)/rate for ratio,rate in RATES)
DRAW_BITS = 106


def lengths(folds):
    bits = 19
    for f in folds:
        bits -= f
        yield 1 << bits


def fixed(folds):
    """Fixed front, nonce table, three caps, bridge, balanced body, low tail."""
    terminal = 1 << (19-sum(folds))
    fields = 3 + terminal  # three bridge answers
    for f in folds:
        active = range(6,6+f)
        # f high coefficients, 4 table entries per fold, new sample answers
        # and one piece of advice per currently active sample per fold.
        fields += f + 4*f + active[-1] + sum(active)
    return 6208 + 48 + 3*32 + 16*fields


def payload(i,f):
    # Optimistic for f<4 on the first layer: requires a page remap.
    return (16 << f) - ((4 << f) if i == 0 else 16 if i == 2 else 0)


def degrees(folds, extra=2):
    return tuple(n+f-1+(extra if i == 0 else 0)
                 for i,(n,f) in enumerate(zip(lengths(folds),folds)))


def ingest(domains, ds, folds):
    # Extrapolate the per-lane constants; this is only an identity for 4/4/4.
    return sum(78+n*(187503+44*(d+1)+10*(d+1+2*f))+(d+1+2*f)*185215
               for n,d,f in zip(domains,ds,folds))


@lru_cache(maxsize=None)
def siblings(i,n,q):
    return layer(i,n,q)


def options(i,n,f,m):
    """Take a fresh digest when the draw crosses a six-position boundary."""
    for q in range(5,25):
        if (n+s.MASK[i])**q > 2*n**q:
            continue
        bad = (m+s.MASK[i]+20)*s.ceildiv(1 << 40,n)
        t = min(s.POOL_CAP,(1895 << (40*q-75))//bad**q)
        if not t:
            continue
        if q <= 4+6*s.EXTRA[i]:
            assert t == s.ticket(i,n,m,q)
        if q*(16 << f)+40 > 1 << 20:
            continue
        choice = s.Choice(n,q,t,(m,),q*payload(i,f)+siblings(i,n,q))
        if choice.mean <= WORK_CAP:
            yield choice
        if t == s.POOL_CAP:
            break


def rates(raw):
    @lru_cache(maxsize=None)
    def choices(i,n,d,f,k,reference=False):
        if n%(8*k) or (2*n - (1 << (n-1).bit_length()))%(8*k):
            return ()
        fit, search = s.model(i,raw[i],s.POWER[i],dimension=d+1)
        if reference:
            m = SCHEDULE[i][1]
            assert fit(n,m,1 << RETAINED[i])
        else:
            terms = search(n)
            if terms is None:
                return ()
            m = terms[0]
            assert fit(n,m,terms[-1])
        return tuple(c for c in options(i,n,f,m)
                     if not reference or c.q == SCHEDULE[i][-1])
    return choices


def evaluate(choices, folds, domains, extra=2, reference=False):
    ds = degrees(folds,extra)
    columns = []
    for i,(ns,d,f,k) in enumerate(zip(domains,ds,folds,lengths(folds))):
        points = sorted((c for n in ns for c in choices(i,n,d,f,k,reference)),
                        key=lambda c: (c.cost,-c.ticket))
        # For a fixed layer, lower cost and higher ticket dominate for
        # first-eligible size, trial count and nominal draw bit requirement.
        front = []
        for c in points:
            if not front or c.ticket > front[-1].ticket:
                front.append(c)
        if not front:
            return
        columns.append(front)
    return choose(columns, fixed(folds))


def choose(columns, overhead):
    # Skip combinations that cannot improve the cheapest passing size so far.
    best = None
    for plan in product(*columns):
        mean = overhead+sum(c.cost for c in plan)
        if best and mean >= best[0]:
            continue
        if sum(map(s.nonce_minimum,plan)) > DRAW_BITS:
            continue
        m,_,p99 = s.work(plan)
        if p99 > WORK_CAP:
            continue
        best = mean, plan, m, p99
    if best:
        return best


def shortened(raw, domains, omitted):
    """Optimistic reallocation of 192 live pages between lanes and degree."""
    # Reserve exactly enough low coefficients to hold all live pages. Work
    # backwards so the next 16-way fold always has complete input groups.
    tail = s.ceildiv(128*12, 16-omitted)
    lows = (tail*256,tail*16,tail)
    choices = rates(raw)
    columns = []
    for i,(ns,k,aligned) in enumerate(zip(domains,lows,lengths(REFERENCE))):
        d = k + (5 if i==0 else 3)
        rows = []
        for n in ns:
            for c in choices(i,n,d,4,aligned):
                extra = (4-omitted)*16*c.q if i == 0 else 0
                rows.append(s.Choice(c.n,c.q,c.ticket,c.terms,c.cost+extra))
        columns.append(rows)
    best = choose(columns, fixed(REFERENCE)-16*(128-tail))
    if best:
        mean, plan, _, p99 = best
        print("shortened",omitted,lows,round(float(mean),3),
              [c.q for c in plan], [c.n for c in plan], [c.ticket for c in plan],
              [c.terms[0] for c in plan], p99)
    return best


def simulate(label, result, samples):
    """Use independent sampled path histograms for a policy sensitivity check."""
    from collections import Counter
    from random import Random
    from nine_adaptive import BATCH, Layer, optimize

    mean, plan, _, _ = result
    wire = mean - sum(siblings(i,c.n,c.q) for i,c in enumerate(plan))
    assert int(wire) == wire
    for seed in range(4):
        layers = []
        for i,c in enumerate(plan):
            rng = Random(674+seed*1009+i)
            cost, heap = s.w.model.path_functions(i,c.n)
            hist = Counter()
            for j in range(samples):
                draws = [(rng.getrandbits(40)*c.n) >> 40 for _ in range(c.q)]
                x = cost(draws)
                if j < 8:
                    assert x == heap(draws)
                hist[x] += 1
            layers.append(Layer(hist,c.ticket/(1 << 64),128*BATCH))
        row,_ = optimize(layers,223,1000.,fixed=int(wire))
        print("sample",label,seed,223,int(wire),round(row['mean'],3),
              round(sum(row['missing']),6),row['p99'],row['p999'])


def static_fits(folds, domains, result):
    ds = degrees(folds)
    return (all(s.dimension_fits(i,d+1) for i,d in enumerate(ds))
            and ingest(domains,ds,folds) <= 272981392768776-250000000000000
            and all(c.q*(16 << f) <= 5376 for c,f in zip(result[1],folds))
            and all(c.q <= 4+6*s.EXTRA[i] for i,c in enumerate(result[1])))


def show(label, folds, domains, result, extra=2):
    if not result:
        print(label,folds,"no passing screen point")
        return
    mean,plan,trials,p99 = result
    qs = tuple(t.q for t in plan)
    ds = degrees(folds,extra)
    print(label,''.join(map(str,folds)),domains,ds,list(lengths(folds))[-1],
          tuple(t.terms[0] for t in plan),qs,tuple(t.ticket for t in plan),
          int(fixed(folds)+sum(t.q*payload(i,f) for i,(t,f) in enumerate(zip(plan,folds)))),
          round(float(mean),3),round(trials/1e9,3),round(p99/1e9,3),
          sum(map(s.nonce_minimum,plan)),max(q*(16 << f) for q,f in zip(qs,folds)),
          ingest(domains,ds,folds))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage',type=Path,help="candidate29 with rows/lean")
    parser.add_argument('--all',action='store_true')
    parser.add_argument('--samples',type=int,default=0,
                        help="simulate four path histograms per layer at this sample size")
    args = parser.parse_args()
    raw = [s.bands((args.stage/f'rows/lean/PackedBandLayer{i}.lean').read_text(),i)[0]
           for i in range(3)]
    assert fixed(REFERENCE) == 11280
    assert degrees(REFERENCE) == (32773,2051,131)
    assert tuple(lengths(REFERENCE)) == (32768,2048,128)
    assert fixed(REFERENCE)+sum(q*payload(i,4) for i,(*_,q) in enumerate(SCHEDULE)) == 19520
    # Match the raw first-eligible fixture and the three-stage packing identity.
    assert 6208+5192+17*256+11*256+9*240 == 20728
    assert 20728-17*64-(21*8-48) == 19520
    assert ingest(DOMAINS,degrees(REFERENCE),REFERENCE) == 19541757304132
    choices = rates(raw)
    exact = tuple((n,) for n in DOMAINS)
    base = evaluate(choices,REFERENCE,exact,reference=True)
    for i in range(3):
        s.static_bounds(i)
    assert static_fits(REFERENCE,DOMAINS,base)
    assert tuple(c.ticket for c in base[1]) == NEW
    assert abs(float(base[0])-40134.213317069414) < 1e-8
    assert tuple(s.nonce_minimum(c) for c in base[1]) == (35,37,34)
    print("case folds domains degrees terminal_low agreements draws tickets fixed_wire"
          " mean_bytes mean_B p99_B draw_bits largest_raw_group ingest_proxy")
    show('reference',REFERENCE,DOMAINS,base)
    for extra in (0,1,2):
        show(f'pad+{extra}',REFERENCE,DOMAINS,evaluate(choices,REFERENCE,exact,extra),extra)
    grid = tuple(tuple(n*s.UNIT for n in ns) for ns in (
        (16,20,24,28,32), (12,16,20,24,28,32), (6,8,10,12,14,16,24,32)))
    for omitted in range(5):
        result = shortened(raw,grid,omitted)
        if omitted == 0:
            dense = result
    print('dense on reference domains')
    same = shortened(raw,exact,0)
    if args.samples:
        simulate("reference",base,args.samples)
        simulate("dense",dense,args.samples)
        if same:
            simulate("dense-current",same,args.samples)
    variations = list(product(range(2,7),repeat=3))
    assert {tuple(lengths(f))[-1] for f in variations} == {1 << n for n in range(1,14)}
    for tag,domains in (("current",exact),("grid",grid)):
        rows = []
        for folds in variations:
            result = evaluate(choices,folds,domains)
            if result:
                rows.append((result[0],folds,tuple(c.n for c in result[1]),result))
        print(tag, len(variations), "geometries",len(rows),"surviving")
        seen = set()
        for _,folds,ns,result in sorted(rows):
            if sum(folds) not in seen or args.all:
                show('by-tail',folds,ns,result)
                seen.add(sum(folds))
        strict = [r for r in sorted(rows) if static_fits(*r[1:])]
        print(tag, "ranked points fitting existing seed, ingest proxy, row and digest limits", len(strict))
        for _,folds,ns,result in strict[:3]:
            show('strict',folds,ns,result)
        for _,folds,ns,result in sorted(rows)[:5]:
            show('rank',folds,ns,result)


if __name__ == '__main__':
    main()

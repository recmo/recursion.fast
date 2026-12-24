"""Screen Merkle-only Canopy replacements. No security or runtime guarantees."""
from dataclasses import dataclass
from functools import cache
from itertools import product
from math import ceil, expm1, log1p, log2
from pathlib import Path
import argparse
import csv

from first_eligible import layer
from headroom import BATCH, FIXED, RATE
from revive import DEN, SCHEDULE, ticket

with (Path(__file__).resolve().parents[2]/'ratios.csv').open() as f:
    RATIOS = {r['component']: float(r['recommended']) for r in csv.DictReader(f)}

@dataclass(frozen=True)
class Cost:
    wire: float = 0
    trace: float = 0
    hashes: float = 0  # prover keyed permutation equivalents
    checks: float = 0  # verifier oracle calls
    plan: str = ''

    def __add__(self, other):
        return Cost(self.wire+other.wire, self.trace+other.trace,
                    self.hashes+other.hashes, self.checks+other.checks,
                    ' '.join(filter(None, (self.plan, other.plan))))

    def delta(self, old):
        return self + Cost(-old.wire, -old.trace, -old.hashes, -old.checks)


def touched(n, q):
    return 1 if n == 1 else -n*expm1(q*log1p(-1/n))


@cache
def path(h, q, depth, inner):
    # h and depth in bits. Existing inner verifier replays individual paths.
    if inner:
        calls = q*depth//2
        return Cost(96*calls, 168*calls, 2*((1<<h)-(1<<(h-depth)))//3, calls)
    child = touched(1<<h, q)
    siblings = checks = 0
    for j in range(1, depth+1):
        parent = touched(1<<(h-j), q)
        siblings += 2*parent-child
        checks += parent
        child = parent
    return Cost(32*siblings, 104*checks, (1<<h)-(1<<(h-depth)), checks)


def fs(words, calls):
    return Cost(32*words, 32*words+72*calls, calls, calls)


def draws(kind, rate, bits):
    # rate = log2(expansion). WHIR uses paper's m=10 approximation.
    # BEEP interpolates the effective agreement exponents of #1053.
    gain = rate/2-log2(1.05) if kind == 'WHIR' else .75*rate
    return ceil(bits/gain)


class Model:
    def __init__(self, kind, inner, bits=134, max_log=23, service=0, verify=0, force=0):
        self.kind, self.inner, self.bits, self.limit = kind, inner, bits, max_log
        self.force = force
        self.service, self.verify = service, verify

    def price(self, c):
        return (c.trace if self.inner else c.wire) + self.service*c.hashes/RATE + self.verify*c.checks

    @cache
    def close(self, k, nesting, first):
        """k log2 digest count. First root commitment must be encoded.
        Subsequent folds may send the folded coefficients directly."""
        options = [] if first else [fs(1<<k, 1)+Cost(plan=f'end{1<<k}')]
        for fold in range(1, min(k, 5)+1):
            rem = k-fold
            for rate in range(3, min(16, self.limit-rem)+1):
                h = rem+rate
                q = draws(self.kind, rate, self.bits)
                if q >= 1<<h:
                    continue
                row = 32<<fold
                # One existing cap is replaced. Later commitments add a cap.
                leaves = Cost(row*q, (row+40)*q, (1<<h)*ceil((row+38)/136), q)
                tail = self.close(rem, nesting, False)
                for quad in ([False,True] if self.inner and h%2==0 and h>=6 else [False]):
                    cap = 64 if quad else 1
                    msg = fs((0 if first else cap)+2*fold+1, 2+fold)
                    if first and nesting and nesting == self.force:
                        cuts = self.cuts(h,q,nesting,quad)
                        if not cuts:
                            continue
                        auth = min(cuts,key=self.price)
                    else:
                        auth = self.auth(h, q, nesting, quad)
                    tree = 'Q' if quad else 'B'
                    options.append(Cost(plan=f'{k}:{fold}/{h}/{q}{tree}')+msg+leaves+auth+tail)
        return min(options, key=self.price, default=None)

    @cache
    def auth(self, h, q, nesting, quad):
        plain = path(h,q,h-6 if quad else h,quad)
        if not nesting:
            return plain
        return min([plain]+self.cuts(h,q,nesting,quad), key=self.price)

    def cuts(self,h,q,nesting,quad=False):
        # Only shrink the digest vector. Roots are sent explicitly (Fig. 4).
        options = []
        for k in range(6 if quad else 1, h, 2 if quad else 1):
            if (1<<k) <= q or (quad and k==6):
                continue
            bottom = path(h,q,h-k,quad)
            reduction = fs(touched(1<<k,q)+1+2*k, 2*k+4)
            top = self.close(k,nesting-1,True)
            if top is None:
                continue
            options.append(Cost(plan=f'C{h-k}(')+bottom+reduction+top+Cost(plan=')'))
        return options


@cache
def control(qs):
    size = 19520
    probs = []
    calls = 0
    for i, ((n,m,_,old),q) in enumerate(zip(SCHEDULE, qs, strict=True)):
        size += float(layer(i,n,q))+(q-old)*(256,256,240)[i]
        probs.append(-expm1(BATCH*log1p(-ticket(i,n,m,q)/DEN)))
        calls += (q-old)*(1+log2(n/old))
    # Phase-type distribution handles equal ticket probabilities too.
    state = [1.,0.,0.]
    for step in range(1,100000):
        for i in reversed(range(3)):
            move = state[i]*probs[i]
            state[i] -= move
            if i < 2:
                state[i+1] += move
        if sum(state) <= .05:
            return size, calls, step*BATCH, sum(BATCH/p for p in probs)
    raise ValueError('search exceeds grid')


def pages(trace):
    blocks = (trace+1)//136+1
    rows = 128*ceil((blocks+449)/128)
    return 84+2+3+ceil(150*rows/4096)+ceil((ceil((trace+1)/8)+597)/4096)


def evaluate(qs, outer, inner, args):
    base, calls, p95, mean = control(qs)
    tr = ceil(278999+inner.trace)
    live = pages(tr)+args.extra_pages*bool(inner.plan)
    size = base+outer.wire+272*(ceil(live/16)-12)
    work = outer.hashes+inner.hashes
    # Extra circuit/encoder costs are unknown. Expose budgets for those terms.
    secure = FIXED+(p95+work)/RATE + args.extra_s
    timed = (16.612+p95*2.01854/108.16e6)*RATIOS['timed_final']+work/RATE
    local = 37.51864+(calls+outer.checks)*args.us/1000
    verify = local*RATIOS['verifier']+args.extra_ms
    return dict(schedule='/'.join(map(str,qs)), size=round(size,2),
                secure95=round(secure,4), secure_mean=round(FIXED+(mean+work)/RATE+args.extra_s,4),
                timed95=round(timed,4), verify=round(verify,4), pages=live, trace=tr,
                intermediate=ceil(166408+inner.wire), queries=ceil(1585+inner.checks),
                extra_calls=round(calls+outer.checks,1),
                fit=secure<=20 and timed<=20 and verify<=64 and live<=256 and 1585+inner.checks<=16384,
                outer=outer.plan, inner=inner.plan)


def sweep(args):
    schedules = list(product((17,18),(11,12),(9,10)))
    for qs in schedules:
        yield dict(config='control',kind='-',**evaluate(qs,Cost(),Cost(),args))
    for kind in ('WHIR','BEEP'):
        # Sample additional points on the time/size frontier. Prices in
        # bytes per service second or bytes per additional verifier call.
        aa = [Model(kind,False,args.bits,args.max_log,force=args.depth-1 if args.force else 0,verify=v) for v in (0,32,256)]
        bb = [Model(kind,True,args.bits,args.max_log,force=args.depth-1 if args.force else 0,service=v) for v in (0,5000,50000)]
        old = path(22,27,16,True)
        inners = list(dict.fromkeys(x.delta(old) for b in bb for x in b.cuts(22,27,args.depth,True)))
        for qs in schedules:
            q = qs[0]
            prev = path(23,q,23,False)
            prev = Cost(float(layer(0,1<<23,q)),0,prev.hashes,prev.checks)
            outers = list(dict.fromkeys(x.delta(prev) for a in aa for x in a.cuts(23,q,args.depth)))
            for name,xx,yy in [('L0',outers,[Cost()]),('inner',[Cost()],inners),
                               ('both',outers,inners)]:
                for x,y in product(xx,yy):
                    yield dict(config=name,kind=kind,**evaluate(qs,x,y,args))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits',type=int,default=134)
    parser.add_argument('--depth',type=int,choices=(1,2,3),default=2)
    parser.add_argument('--max-log',type=int,choices=range(20,25),default=23)
    parser.add_argument('--us',type=float,default=5,help='local us per additional outer query')
    parser.add_argument('--extra-ms',type=float,default=0,help='additional official verification ms')
    parser.add_argument('--extra-s',type=float,default=0,help='additional official secure seconds')
    parser.add_argument('--extra-pages',type=int,default=0)
    parser.add_argument('--force',action='store_true',help='require a second Canopy cut on the first residual tree at depth >= 2')
    parser.add_argument('--csv',type=Path)
    args = parser.parse_args()
    rows = list(sweep(args))
    if args.csv:
        with args.csv.open('w') as f:
            writer = csv.DictWriter(f, fieldnames=rows[0])
            writer.writeheader()
            writer.writerows(rows)
    print(len(rows),'rows. config backend screen schedule bytes secure95 timed95 verify pages trace plans')
    for key in dict.fromkeys((r['config'],r['kind']) for r in rows):
        group = [r for r in rows if (r['config'],r['kind'])==key]
        for screen in ('all','fit'):
            ok = [r for r in group if screen=='all' or r['fit']]
            if not ok:
                print(*key,screen,'none')
                continue
            r = min(ok,key=lambda r:(r['size'],r['trace'],r['secure95']))
            print(*key,screen,*(r[k] for k in ('schedule','size','secure95','timed95','verify','pages','trace','outer','inner')))


if __name__ == '__main__':
    main()

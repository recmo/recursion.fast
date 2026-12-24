"""Price sharing a residual with the next layer, with and without separate paths."""
from functools import cache
from itertools import product
from math import ceil, log2
import argparse

from canopy import RATE, RATIOS, FIXED, pages, path, touched, fs
from canopy_rates import terminal, intermediate, binary, layer, p95


@cache
def residual(i,name,later,share):
    """Delta against matching plain Merkle. share=1 assumes free joint paths."""
    g,q = map(int,name.split('/'))
    b,r = map(int,later.split('/'))
    inner = i==3
    n = 1<<g if inner else g<<18
    domain = 1<<b if inner else b<<18
    k = {0:2048,1:128,3:512}[i]
    width = {0:256,1:256,3:512}[i]
    if inner:
        old = path(g,q,g-6,True)
        top = path(b,r,b-6,True)
        auth,work,calls = top.trace,top.hashes,top.checks
    else:
        auth = 32*binary(domain,r)
        work,calls = domain-1,binary(domain,r)+touched(domain,r)-1
    choices = []
    for d in (range(2,g-6,2) if inner else range(1,19)):
        roots = n>>d
        if roots <= q:
            break
        lanes = ceil(roots/k)
        row = 32*lanes
        # The input cap replaces the old cap. Share the rest of the IOPP.
        # Price one evaluation per lane and a degree-two batching sumcheck.
        rounds = int(log2(k))
        msg = fs(touched(roots,q)+lanes+2*rounds+1, 2*rounds+4)
        if inner:
            bottom = path(g,q,d,True)
            delta = bottom.trace-old.trace+msg.trace+r*row
            delta_checks = 0
            saved = old.hashes-bottom.hashes
        else:
            delta = 32*(binary(n,q)-binary(roots,q))-float(layer(i,n,q))+msg.wire+r*row
            delta_checks = msg.checks-binary(roots,q)-touched(roots,q)+1
            saved = roots-1
        separate = work+domain*ceil((row+38)/136)
        fused = domain*(ceil((width+row+38)/136)-ceil((width+38)/136))
        # Fractional sharing is a sensitivity dial, not a protocol.
        extra = (share*fused+(1-share)*separate-saved+msg.hashes)/RATE
        delta += (1-share)*(auth+(40*r if inner else 0))
        if not inner:
            delta_checks += (1-share)*(calls+r)
        choices.append((delta,extra,delta_checks,d,lanes))
    return min(choices)


def run(share,elasticity,exponent,us):
    pools = [list(terminal(i,[],elasticity,exponent)) for i in range(3)]
    pools += [list(intermediate(i,[],elasticity,.5)) for i in range(2)]
    best = {}
    for i in (0,1,3):
        data = [(residual(i,x.name,y.name,share),x.name,y.name)
                for x,y in product(pools[i],pools[i+1])]
        print(('L0','L1','L2','J0')[i], 'best matched delta',min(data))
    # Keep both the baseline and the smallest-wire cut for each pair.
    # Sample placement combinations independently. Equal winners prefer slack.
    for j in (False,True):
        pairs = []
        for x,y in product(*pools[3:]):
            delta,sec,_,d,_ = residual(3,x.name,y.name,share) if j else (0,0,0,0,0)
            live = pages(ceil(278999+x.size+y.size+delta))
            if live <= 256:
                pairs.append((272*(ceil(live/16)-12),x.seconds+y.seconds+sec,x.name,y.name,d))
        fastest = {}
        for v in pairs:
            fastest[v[0]] = min(fastest.get(v[0],v),v)
        for a,b,c in product(*pools[:3]):
            t = FIXED+a.seconds+b.seconds+c.seconds+p95((a.prob,b.prob,c.prob))
            for l0,l1 in product((False,True),repeat=2):
                u = residual(0,a.name,b.name,share) if l0 else (0,)*5
                v = residual(1,b.name,c.name,share) if l1 else (0,)*5
                calls = a.calls+b.calls+c.calls+u[2]+v[2]
                ms = (37.51864+us*calls/1000)*RATIOS['verifier']
                if ms>64:
                    continue
                for extra,sec,x,y,d in fastest.values():
                    secure = t+sec+u[1]+v[1]
                    if secure>20:
                        continue
                    size = 40134.213317+a.size+b.size+c.size+extra+u[0]+v[0]
                    key = ('L0 ' if l0 else '')+('L1 ' if l1 else '')+('J0' if j else '')
                    row = (round(size,1),round(secure,3),round(ms,2),a.name,b.name,c.name,x,y,u[3:],v[3:],d)
                    best[key] = min(best.get(key,row),row)
    for k in sorted(best):
        print(k or 'plain',*best[k])


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--share',type=float,default=0)
    p.add_argument('--elasticity',type=float,default=.5)
    p.add_argument('--exponent',type=float,default=0)
    p.add_argument('--us',type=float,default=5)
    args = p.parse_args()
    if not 0<=args.share<=1:
        p.error('share must be in [0,1]')
    run(**vars(args))

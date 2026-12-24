"""Sensitivity screen only. Changed dimensions require new Lean bounds."""
from itertools import product
from math import ceil
import fold_screen as f
import schedule_screen as s
import revive as r
from first_eligible import layer
from fast_cost import RATE
from headroom import FIXED


def price(bits, folds, states, exponent, first_width=176):
    # Keep domain sizes, estimate how agreement varies with dimension.
    # Preserve the #1053 effective draw masks and nonce envelope.
    opts = []
    remaining = bits - 2
    for i, (n, old, _, _) in enumerate(r.SCHEDULE):
        remaining -= folds[i]
        m = ceil(old * 2**((remaining - (15, 11, 7)[i])*exponent))
        width = 16 << folds[i]
        if i == 0 and bits == 21:
            width = first_width
        if i == 2:
            width -= 16
        variants = []
        for q in range(6, r.SCHEDULE[i][3]+2):
            t = s.ticket(i,n,m,q)
            if t and t*120_000_000 >= s.DEN:
                variants.append(s.Choice(n,q,t,(m,),q*width+layer(i,n,q)))
        opts.append(variants)
    head = f.fixed(folds) - (0 if bits == 21 else 16*(1 << remaining))
    head += {6:0,4:1776,3:3664}[states]
    results = []
    for plan in product(*opts):
        if sum(map(s.nonce_minimum,plan)) > 106:
            continue
        mean, _, p99 = s.work(plan)
        if mean > 110_000_000:
            continue
        results.append((round(head+sum(float(t.cost) for t in plan),2),
                        tuple(t.q for t in plan),round(FIXED+mean/RATE,2),round(FIXED+p99/RATE,2)))
    return min(results, default=None)


def incoming():
    # Keep cap 64, two levels, even heights. Match the baseline query
    # exponents at square-root agreement. The extra bytes cover only the
    # transmitted opening rows, paths and residual coefficients.
    for h0, h1 in ((22,20), (22,22), (24,20), (24,22)):
        best = None
        for a,b in product((7,8), (4,5,6)):
            k0 = 22-a
            k1 = k0-b
            q0 = ceil(27*8/(h0-k0))
            q1 = ceil(20*11/(h1-k1))
            # Ideal interleaving for a=7 requires a new lane embedding.
            w0, w1 = 8*(194 >> (8-a)), 16 << b
            cut = 79272 + 34560 - q0*(w0+40+168*((h0-6)//2)) - q1*(w1+40+168*((h1-6)//2))
            cut -= 16*((1 << k1)-512)
            leaves = (1 << h0)*w0 + (1 << h1)*w1
            base = (1 << 22)*1552 + (1 << 20)*512
            candidate = (cut,(a,b),(q0,q1),round(leaves/base,2))
            best = max(best,candidate) if best else candidate
        print('incoming',h0,h1,'cut, folds, draws, leaf bytes ratio',best)


if __name__ == '__main__':
    for e in (0, .5, 1):
        for f0 in product((3,4),repeat=3):
            if sum(f0) >= 10:
                print(e,f0,price(20, f0, 4, e))
    print('21 bits, eliminated',price(21,(4,4,4),6,0))
    print('21 bits, packed', price(21,(4,4,4),6,0,160))
    print('20 bits, three states', price(20,(3,4,4),3,0))
    incoming()

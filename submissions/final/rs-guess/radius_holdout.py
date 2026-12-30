"""Estimate selector work and bytes, holding domains and draw counts fixed."""
import argparse
import json
from fractions import Fraction
from pathlib import Path

import numpy as np

import grades
from internal import holdout
import joint
import stopping


def measure(label):
    policy, opts = holdout.train(1600, 26)
    for seed in (769071, 2950122):
        _, size, mandatory, work = stopping.evaluate(policy, 50000, seed, **opts)
        print(label, seed, 'mean bytes', size.mean(), 'mandatory', mandatory.mean(),
              'total', work.mean(), 'p99', np.quantile(work, .99), flush=True)


def draw_screen(layout, original):
    """Single-layer targets at equal tickets and at a trial-count budget."""
    # The 26 selector windows give a reference workload, not a time cap.
    budget = 26 * stopping.WINDOW
    total = sum(Fraction(joint.U, t) for t in stopping.TS)
    for i, (n,q,marked,current) in enumerate(layout):
        assert current == stopping.TS[stopping.TICKETS[i]]
        available = budget - total + Fraction(joint.U,current)
        assert available > 0
        floor_ticket = -(-joint.U * available.denominator // available.numerator)
        def price(m):
            mass = (m+20)*((joint.R+n-1)//n)
            return (1895 << (64+40*(q-1)-139))//mass**(q-1)
        def maximum(ticket):
            lo,hi = 0,n
            assert price(lo)>=ticket>price(hi)
            while hi-lo>1:
                mid = (lo+hi)//2
                if price(mid)>=ticket:
                    lo = mid
                else:
                    hi = mid
            return lo
        print('layer',i,'draws',q-1,'same ticket',maximum(original[i][3]),
              '26 windows',maximum(floor_ticket),
              'mandatory ticket mean at current marks',float(Fraction(joint.U,price(marked-20))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--predict', action='store_true', help='use the L0 and L1 bounds in RadiusPredict.md')
    group.add_argument('--cut', action='store_true', help='use the three bounds in RadiusCut.md')
    group.add_argument('--basis', action='store_true', help='use the L0 and L1 bounds in RadiusBasis.md')
    group.add_argument('--shift', action='store_true', help='use the paper bounds in RadiusShift.md')
    group.add_argument('--blend', action='store_true', help='use the paper bounds in RadiusBlend.md')
    args = parser.parse_args()
    method = 'predict' if args.predict else 'cut' if args.cut else 'basis' if args.basis else 'shift' if args.shift else 'blend' if args.blend else 'radius'
    measure('baseline')
    covers = json.loads(Path(__file__).with_name('radius_covers.json').read_text())
    if method != 'radius':
        for i,c in enumerate(covers):
            source = 'cut' if args.predict and i==2 else 'shift' if args.basis and i == 2 else method
            path = Path(__file__).with_name(f'radius_{source}{i or ""}.json')
            c['m'] = json.loads(path.read_text())[0]
    layers = []
    layout = []
    for layer, c in zip(stopping.LAYERS, covers, strict=True):
        assert (layer.n, layer.bits) == (c['n'], c['bits'])
        m, n, q = c['m'], layer.n, layer.draws
        mass = (m + 20) * ((joint.R + n - 1) // n)
        ticket = (1895 << (64 + 40*q - 139)) // mass**q
        layers.append(layer._replace(agreement=m))
        layout.append((n, q, m + 20, ticket))
    original = grades.LAYOUT
    grades.LAYOUT = tuple(layout)
    stopping.LAYERS = tuple(layers)
    stopping.TS = joint.wire_thresholds(layers)
    for j, (_, _, _, t), widths in zip(stopping.TICKETS, layout, grades.schedule(1600), strict=True):
        assert min(widths) >= 229 and ((33 << 51)*t + 4440) << 139 <= 295 << min(widths)
        stopping.TS[j] = t
    if method != 'radius':
        print('tickets', [row[3] for row in layout], flush=True)
    if method in ('shift','basis','cut','predict'):
        draw_screen(layout, original)
    measure(method)
    if args.predict:
        # Test one fewer L0 draw including the selector work omitted by draw_screen.
        n,q,marked,_ = layout[0]
        q -= 1
        mass = marked*((joint.R+n-1)//n)
        layout[0] = (n,q,marked,(1895 << (64+40*q-139))//mass**q)
        layers[0] = layers[0]._replace(draws=q)
        grades.LAYOUT = tuple(layout)
        stopping.LAYERS = tuple(layers)
        stopping.TS = joint.wire_thresholds(layers)
        # Keep the existing 229-bit floor at the three lowest L0 depths.
        schedule = tuple(tuple(max(w,229) for w in row) for row in grades.schedule(1600))
        for j,(_,_,_,t),widths in zip(stopping.TICKETS,layout,schedule,strict=True):
            assert min(widths)>=229 and ((33 << 51)*t+4440) << 139 <= 295 << min(widths)
            stopping.TS[j] = t
        opts = dict(recover=True, grades=schedule,
                    fixed_saving=1344+688+joint.ROWS[0])
        policy = stopping.train(100000,401,26,6,35814,400,**opts)
        for seed in (769071,2950122):
            _,size,mandatory,work = stopping.evaluate(policy,50000,seed,**opts)
            print('14 draws',seed,'mean bytes',size.mean(),'mandatory',mandatory.mean(),
                  'total',work.mean(),'p99',np.quantile(work,.99),flush=True)


if __name__ == '__main__':
    main()

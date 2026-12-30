"""Model a middle-layer draw reduction at fixed commitment hash work."""
import argparse
import json
from pathlib import Path

import numpy as np

import grades
import joint
import stopping
from radius_tail import S, screen, tail, ticket, unfinished


def commitment_permutations(layers):
    # Oracle key, five-byte query header, and the complete row.
    # Each internal pair fits in one rate block even with the key.
    return sum(l.n*((32+5+w)//136+1)+l.n-1
               for l,w in zip(layers,(224,256,256),strict=True))


def main(fresh=False, extra=False, identity=False, spectral=False, prices=False, middle=False,
         sequential=False, moments=False, forced=False, stride=False, adaptive=False, top=False, closure=False, hinge=False, slots=False, split=False, ladder=False, partition=False, rungs=False, pool=False, ripple=False, secant=False, mesh=False, step=False):
    mesh = mesh or step
    ripple = ripple or secant or mesh
    pool = pool or ripple
    rungs = rungs or pool
    partition = partition or rungs
    ladder = ladder or partition
    split = split or ladder
    slots = slots or split
    hinge = hinge or slots
    closure = closure or hinge
    top = top or closure
    adaptive = adaptive or top
    stride = stride or adaptive
    forced = forced or stride
    moments = moments or forced
    sequential = sequential or moments
    middle = middle or sequential
    prices = prices or middle
    spectral = spectral or prices
    identity = identity or spectral
    fresh = fresh or identity
    sites = (12582912,6029312,2490368)
    marks = tuple(json.loads(Path(__file__).with_name(f'radius_{name}.json').read_text())[0]
                  for name in ('fresh' if fresh else 'predict','middle1' if middle else 'move1','identity2' if identity else 'cut2'))
    draws = (14 if slots else 15,11,9)
    assert marks == (88100 if fresh else 90500,6950 if middle else 7100,568 if identity else 590)
    if spectral:
        from radius_spectral import HINGE_MARKS, CLOSURE_MARKS, STRIDE_MARKS, FORCED_MARKS, MOMENT_MARKS, PRICE_MARKS, SEQUENTIAL_MARKS, m
        first_marks = 62500 if step else 63000 if mesh else 63500 if secant else 64000 if partition else 65000 if ladder else 66000 if split else 67322 if slots else HINGE_MARKS if hinge else CLOSURE_MARKS if closure else FORCED_MARKS if forced else MOMENT_MARKS if moments else SEQUENTIAL_MARKS if sequential else PRICE_MARKS if prices else m
        marks = (first_marks, 5600 if rungs else STRIDE_MARKS if stride else marks[1], marks[2])
    if adaptive:
        final = json.loads(Path(__file__).with_name('radius_ripple2.json' if ripple else 'radius_pool2.json' if pool else 'radius_top2.json' if top else 'radius_adaptive2.json').read_text())[0]
        assert final == (510 if ripple else 515 if pool else 530 if top else 560)
        marks = (*marks[:2], final)
    assert all(n**32 <= 2**760 for n in sites)
    original = stopping.LAYERS
    layers = tuple(l._replace(n=n,agreement=m,draws=q)
                   for l,n,m,q in zip(original,sites,marks,draws,strict=True))
    assert commitment_permutations(layers) == commitment_permutations(original)
    print('leaves',sum(sites),'commitment permutations',commitment_permutations(layers))
    if fresh and not extra:
        for first in ((67322,66000,65000,64000,63500,63000,62500,60000) if slots else (layers[0].agreement,)):
            trial = (layers[0]._replace(agreement=first), *layers[1:])
            if slots:
                print("one-draw screens at L0",first,flush=True)
            for i in range(len(layers)):
                screen(i,trial)
        if slots:
            return
    stopping.LAYERS = layers
    grades.LAYOUT = tuple((l.n,l.draws,l.agreement+20,ticket(l)) for l in layers)
    stopping.TS = joint.wire_thresholds(layers)
    schedule = tuple(tuple(max(w,229) for w in row) for row in grades.schedule(1600))
    for j,l,widths in zip(stopping.TICKETS,layers,schedule,strict=True):
        t = ticket(l)
        assert ((33 << 51)*t+4440) << 139 <= 295 << min(widths)
        stopping.TS[j] = t
    print('tickets', [ticket(l) for l in layers], 'minimum bits', list(map(min,schedule)))
    bits = joint.allocate(stopping.TS)
    if moments:
        # Reserve 26 windows for each ticket within its existing suffix.
        group = (set(range(13)) - {4}) | {14}
        for j in stopping.TICKETS:
            while 2**bits[j] <= 26*stopping.WINDOW:
                donors = [i for i in range(len(bits)) if (i in group)==(j in group)
                          and bits[i] > (25 if i in stopping.TICKETS else 1)]
                donor = max(donors,key=lambda i: stopping.TS[i]<<bits[i])
                bits[donor] -= 1
                bits[j] += 1
    assert sum(bits) == 384 and sum(bits[:13])-bits[4]+bits[14] == 256
    # Reserve room for all optional windows on any one ticket.
    attempts = [2**b-(26*stopping.WINDOW if j in stopping.TICKETS else 0)
                for j,b in enumerate(bits)]
    exhaustion = sum(unfinished([t],limit,True)
                     for t,limit in zip(stopping.TS,attempts,strict=True))
    assert exhaustion << 40 < S
    print('nonce bits',bits,'mandatory exhaustion bound',exhaustion/S)
    print('mandatory tail',tail(stopping.TS)/S)
    opts = dict(recover=True,grades=schedule,fixed_saving=1344+688+joint.ROWS[1])
    assert stopping.FIXED-stopping.RECOVERED-opts['fixed_saving']==16568
    if slots:
        opts['fixed_saving'] += joint.ROWS[0]
        assert stopping.FIXED-stopping.RECOVERED-opts['fixed_saving']==16344
        limits = (22,23,25) if split else (18,20,25)
        bound = tail(stopping.TS)
        for i,j in enumerate(stopping.TICKETS):
            remaining = 28_300_000-(limits[i]+1)*stopping.WINDOW
            assert remaining>=0
            if j+1<len(stopping.TS):
                bound += unfinished(stopping.TS[j+1:],remaining,True)
        assert 100*bound<S
        print('bounded policy tail',bound/S)
        horizons = (25,)
    elif extra:
        first = 25 if spectral else 24 if identity else 23
        horizons = (24,25,26) if adaptive else (first,first+1)
    else:
        horizons = (20,22,23,24,25,26) if fresh else (20,22,23,24,26)
    seeds = (571019,820173) if extra else (769071,2950122)
    for windows in horizons:
        policy = stopping.train(100000,401,windows,6,35814,400,**opts)
        if slots:
            for (_,_,table),limit in zip(policy,limits,strict=True):
                table[:windows-limit+1] = False
        for seed in seeds:
            _,size,mandatory,work = stopping.evaluate(policy,200000 if extra else 50000,seed,**opts)
            if mesh:
                i = int(np.argmin(size))
                print('minimum',seed,i,int(size[i]),'trials',int(work[i]),flush=True)
            print(windows,seed,'mean bytes',size.mean(),'mandatory',mandatory.mean(),
                  'total',work.mean(),'p99',np.quantile(work,.99),
                  'under 32 KiB',np.mean(size<32768),flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--fresh',action='store_true')
    parser.add_argument("--extra",action="store_true")
    parser.add_argument("--identity",action="store_true")
    parser.add_argument("--spectral",action="store_true")
    parser.add_argument("--prices",action="store_true")
    parser.add_argument("--middle",action="store_true")
    parser.add_argument("--sequential",action="store_true")
    parser.add_argument("--moments",action="store_true")
    parser.add_argument("--forced",action="store_true")
    parser.add_argument("--stride",action="store_true")
    parser.add_argument("--slots",action="store_true")
    parser.add_argument("--split",action="store_true")
    parser.add_argument("--rungs",action="store_true")
    parser.add_argument("--ripple",action="store_true")
    parser.add_argument("--secant",action="store_true")
    parser.add_argument("--step",action="store_true")
    parser.add_argument("--mesh",action="store_true")
    parser.add_argument("--pool",action="store_true")
    parser.add_argument("--partition",action="store_true")
    parser.add_argument("--ladder",action="store_true")
    parser.add_argument("--hinge",action="store_true")
    parser.add_argument("--closure",action="store_true")
    parser.add_argument("--top",action="store_true")
    parser.add_argument("--adaptive",action="store_true")
    main(**vars(parser.parse_args()))

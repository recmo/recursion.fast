"""Offline selector training and independent paired holdout for the short domains."""
import argparse
import numpy as np
from joint import K, Layer, Model, probes, width, wire_thresholds, U, R, BASE, ROWS

LAYERS = tuple(Layer(n,q,m,b,0,*probes(k,b)) for k,(n,q,m,b) in zip(K,(
    (15204352,15,112000,77),(3801088,12,8100,77),(2752512,9,750,76))))
FIXED = 18936+sum(w*(x.draws-b.draws) for x,b,w in zip(LAYERS,BASE,ROWS))
RECOVERED = 9*16-32
WINDOW = 1 << 20
BIN = 16
TICKETS = (7,14,20)
TS = wire_thresholds(LAYERS)


def costs(i, positions, *, grades=None):
    """Count distinct live children and their parents at each actual depth."""
    n = LAYERS[i].n
    h = (n-1).bit_length()
    deep = 2*n-(1<<h)
    # Sort in left-to-right order, so repeated ancestors are adjacent.
    p = np.sort(positions,axis=1)
    shallow = p >= deep
    nodes = np.where(shallow, (p+n-deep)*2, (1<<h)+p)
    def distinct(v):
        return 1+np.count_nonzero(v[:,1:] != v[:,:-1],axis=1)
    prev = distinct(nodes)
    total = np.zeros(len(nodes),dtype=np.int64)
    for left in range(h):
        nodes >>= 1
        parents = distinct(nodes)
        missing = 2*parents-prev
        if left == 0:
            missing -= shallow[:,0]+np.count_nonzero(shallow[:,1:] & (p[:,1:]!=p[:,:-1]),axis=1)
        total += missing*(8*width(i,left) if grades is None else grades[i][left])
        prev = parents
    # Each layer ends at a byte boundary. Grades are in bits.
    return (total+7)//8


def draw(rng,i,count,grades=None):
    l = LAYERS[i]
    # Avoid overflow of 40 + 24 bits by multiplying unsigned words.
    x = rng.integers(R,size=(count,l.draws),dtype=np.uint64)
    return costs(i,(x*l.n >> 40).astype(np.int64),grades=grades)


def train(samples,seed,horizon,price,target,bonus,*,recover=False,grades=None,fixed_saving=0):
    """Backward induction. price is measured in bytes per complete window.

    A prefix and an incumbent are each rounded to BIN. Model the mandatory
    searches between stages by their geometric waiting times, rounded down
    to full windows. Once those searches exhaust the horizon, finish all
    mandatory tickets with zero optional windows.
    """
    rng = np.random.default_rng(seed)
    hist = []
    for i in range(3):
        value,count = np.unique((draw(rng,i,samples,grades)+BIN//2)//BIN,return_counts=True)
        hist.append((value,count/samples))
    limits = np.array([(int(x.min()),int(x.max())) for x,_ in hist])
    offsets = np.vstack(([0,0],limits.cumsum(axis=0)))
    policies = [None]*3
    x = FIXED-recover*RECOVERED-fixed_saving+BIN*np.arange(offsets[3,0],offsets[3,1]+1)
    future = np.broadcast_to(x-bonus*(x<target),(horizon+1,len(x)))
    for i in reversed(range(3)):
        values,probs = hist[i]
        # Distribution of the minimum over a window, including misses.
        survival = np.exp(WINDOW*np.log1p(-TS[TICKETS[i]]/U*np.cumsum(probs)))
        mass = -np.diff(np.r_[1.,survival])
        a,b = offsets[i]
        idx = np.arange(b-a+1)[:,None]+values[None,:]-values[0]
        policy = np.empty((horizon+1,b-a+1,len(values)),dtype=bool)
        start = np.empty((horizon+1,b-a+1))
        for w in range(horizon+1):
            stop = future[w,idx]
            if w:
                # A draw worse than the incumbent leaves its value unchanged.
                cont = price + np.cumsum(prev*mass,axis=1)+prev*survival
                policy[w] = cont < stop
                prev = np.minimum(cont,stop)
            else:
                policy[w] = False
                prev = stop
            start[w] = prev @ probs
        policies[i] = (int(a),values,policy)
        if i:
            used = np.zeros(samples,dtype=np.int64)
            for t in TS[TICKETS[i-1]+1:TICKETS[i]+1]:
                used += rng.geometric(t/U,samples)
            pmf = np.bincount(np.minimum(used//WINDOW,horizon),minlength=horizon+1)/samples
            future = np.array([pmf @ start[np.maximum(w-np.arange(horizon+1),0)]
                               for w in range(horizon+1)])
    return policies


def evaluate(policies,n,seed,*,recover=False,grades=None,fixed_saving=0):
    # Couple mandatory draws across policies even when earlier stages
    # consume different numbers of optional windows.
    streams = np.random.SeedSequence(seed).spawn(4)
    mandatory = np.random.default_rng(streams[0])
    fixed = FIXED-recover*RECOVERED-fixed_saving
    work = np.zeros(n,dtype=np.int64)
    first = np.full(n,fixed,dtype=np.int64)
    prefix = np.zeros(n,dtype=np.int64)
    extra = np.zeros(n,dtype=np.int64)
    for i,(base,values,policy) in enumerate(policies):
        for t in TS[(TICKETS[i-1]+1 if i else 0):TICKETS[i]+1]:
            work += mandatory.geometric(t/U,n)
        best = draw(mandatory,i,n,grades)
        rng = np.random.default_rng(streams[i+1])
        first += best
        live = np.arange(n)
        while len(live):
            w = np.maximum(0,len(policy)-1-(work[live]+extra[live])//WINDOW)
            p = np.clip((prefix[live]+BIN//2)//BIN-base,0,policy.shape[1]-1)
            k = np.searchsorted(values,(best[live]+BIN//2)//BIN).clip(max=len(values)-1)
            live = live[policy[w,p,k]]
            hits = rng.binomial(WINDOW,TS[TICKETS[i]]/U,len(live))
            extra[live] += WINDOW
            if hits.sum():
                np.minimum.at(best,np.repeat(live,hits),draw(rng,i,hits.sum(),grades))
        prefix += best
    return first,fixed+prefix,work,work+extra


def stage(directory,policy):
    """Apply the experiment to a fresh staged 14-column Rust terminal."""
    import re
    from pathlib import Path
    dest = Path(directory)
    # Physical batch counts can differ between a service and a local key.
    # Only the selected probe nonces contribute to the policy state.
    transcript = dest.parents[1]/'pin/src/crates/fs6/src/transcript.rs'
    tr = transcript.read_text()
    marker = 'let (nonce, a, asked) = least_nonce_t(self.o, &prefix, t);'
    assert tr.count(marker)==1 and 'logical_probes' not in tr
    tr = tr.replace('pub candidates: u64,','pub candidates: u64,\n    pub logical_probes: u64,')
    tr = tr.replace('candidates: 0,','candidates: 0,\n            logical_probes: 0,')
    tr = tr.replace(marker, marker+'\n        self.logical_probes += nonce + 1;')
    transcript.write_text(tr)
    placement = dest/"placement.rs"
    placement.write_text(placement.read_text().replace("SAVE, 18936",f"SAVE, {FIXED}"))
    profile = (dest/'profile.rs').read_text()
    assert '267764471396' in profile and '2 * 16' in profile
    bits = Model(LAYERS).metrics()[-1]
    src = profile[:profile.index('pub(super) const LEVELS')]
    src = re.sub(r'const N: .*',f'const N: [usize; 3] = {[l.n for l in LAYERS]};',src)
    src = re.sub(r'const QUERY_BITS: .*',f'const QUERY_BITS: [usize; 3] = {[bits[j] for j in TICKETS]};',src)
    src += 'pub(super) const LEVELS: [Level; 3] = [\n'
    for i,l in enumerate(LAYERS):
        prices = [v+2+(l.seed if j<3 else 0) for j,v in enumerate(l.cuts)]
        src += (f'    layer({i},{15-4*i},{(l.n-1).bit_length()},{l.draws},{TS[TICKETS[i]]},'
                f'&[block({l.seed},&thresholds({prices}))]),\n')
    (dest/'profile.rs').write_text(src+'];\n')
    wire = (dest/'compact_wire.rs').read_text()
    start = wire.index('    (FRONT + 32,')
    end = wire.index('];',start)
    lines = wire[start:end].splitlines()
    fields = [line[:line.index(',')]+f', {b}),' for line,b in zip(lines,bits,strict=True)]
    wire = wire[:start]+'\n'.join(fields)+'\n'+wire[end:]
    wire = wire.replace('use super::{QUERY_BITS, ROW, SUFFIX};','use super::{ROW, SUFFIX};')
    wire = wire[:wire.index('// For 14 columns')]+wire[wire.index('fn stream_order()'):]
    (dest/'compact_wire.rs').write_text(wire)
    opening = (dest/'opening.rs').read_text()
    assert opening.count('tree::choose(o, i, tr.state())') == 1
    opening = opening.replace('let mut path_sizes', 'let mut search = tree::Search::default();\n    let mut path_sizes')
    opening = opening.replace('tree::choose(o, i, tr.state())','search.choose(o, i, tr.state(), tr.logical_probes)')
    (dest/'opening.rs').write_text(opening)
    tree = (dest/'tree.rs').read_text()
    tree = tree[:tree.index('pub fn choose(')]+Path(__file__).with_name('selector.rs').read_text()
    tree += 'fn continue_search(i:usize, work:u64, prefix:usize, best:usize)->bool {\n'
    if policy is None:
        tree += '    false\n'
    else:
        tree += '    match i {\n'
        for i,(base,values,flags) in enumerate(policy):
            w,p,v = flags.shape
            assert not flags[0].any()
            name = f'stop{i}.bin'
            (dest/name).write_bytes(np.packbits(flags,bitorder='little').tobytes())
            tree += f'''        {i} => {{
            let windows = {w-1}usize.saturating_sub((work / WINDOW) as usize);
            let p = ((prefix + {BIN//2})/{BIN}).saturating_sub({base}).min({p-1});
            let k = {values.tolist()}.partition_point(|&x| x < (best + {BIN//2})/{BIN}).min({v-1});
            let j = (windows * {p} + p) * {v} + k;
            include_bytes!("{name}")[j/8] & (1 << (j%8)) != 0
        }},
'''
        tree += '        _ => unreachable!(),\n    }\n'
    (dest/'tree.rs').write_text(tree+'}\n')


def compress(directory):
    """Test the nine-equation recovery before emitting a shortened proof."""
    from pathlib import Path
    dest = Path(directory)
    (dest/'recover9.rs').write_bytes(Path(__file__).with_name('recover9.rs').read_bytes())
    p = dest/'opening.rs'
    src = p.read_text()
    marker = 'let high = (0..len).map(|_| rd.word()).collect::<Option<Vec<_>>>()?;'
    assert src.count(marker)==1
    src = src.replace(marker, marker+"""
        if i == 2 {
            let mut reconstructed = high.clone();
            recover9::restore(&fold.checks, &mut reconstructed)?;
            if reconstructed != high { return None; }
        }""")
    p.write_text(src)
    p = dest/'mod.rs'
    src = p.read_text()
    marker = '(transport, capture.1.into_inner().unwrap())'
    assert src.count(marker)==1
    src = src.replace('mod signed;', 'mod signed;\nmod recover9;')
    src = src.replace(marker, """let trace = capture.1.into_inner().unwrap();
    (recover9::encode(transport, &trace).expect("polynomial tag"), trace)""")
    p.write_text(src)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--train',type=int,default=100000)
    p.add_argument('--test',type=int,default=50000)
    p.add_argument('--windows',type=int,default=48)
    p.add_argument('--price',type=float,default=6)
    p.add_argument('--bonus',type=float,default=400)
    p.add_argument('--target',type=int,default=38500)
    p.add_argument('--save')
    p.add_argument('--stage',help='fresh staged src/terminal directory')
    p.add_argument('--recover',action='store_true',help='train, report and stage with 112-byte compression')
    p.add_argument('--graded',action='store_true',help='use 7/14, 4/11, 1/8 Merkle grades')
    p.add_argument('--first',action='store_true')
    p.add_argument('--sweep',action='store_true',help='compare price and bonus settings offline')
    p.add_argument('--fixed-seconds',type=float,default=25.,help='modeled time excluding nonce trials')
    p.add_argument('--window-ms',type=float,default=24.,help='modeled time per million (2^20) trials')
    opt = p.parse_args()
    if opt.sweep and (opt.stage or opt.save or opt.first):
        p.error('--sweep is simulation only')
    grades = None
    if opt.graded:
        from grades import BYTE_BITS, stage_native
        grades = BYTE_BITS
        if opt.stage:
            from pathlib import Path
            stage_native(Path(opt.stage))
    if opt.recover and opt.stage:
        compress(opt.stage)
    if opt.first:
        if not opt.stage:
            p.error('--first needs --stage')
        stage(opt.stage,None)
        raise SystemExit
    settings = [(opt.price,opt.bonus)]
    if opt.sweep:
        settings = [(6,400),(6,0),(16,0),(36,0),(36,400)]
    for price,bonus in settings:
        policy = train(opt.train,401,opt.windows,price,opt.target,bonus,recover=opt.recover,grades=grades)
        if opt.stage:
            stage(opt.stage,policy)
        if opt.save:
            np.savez_compressed(opt.save,**{f'{i}_{name}':v for i,row in enumerate(policy)
                                for name,v in zip(('base','values','policy'),row)})
        for seed in (769071,2950122):
            a,b,c,d = evaluate(policy,opt.test,seed,recover=opt.recover,grades=grades)
            assert np.all(b<=a) and np.all(d>=c) and np.all(d-c<=opt.windows*WINDOW)
            for label,x,t in [('first',a,c),('select',b,d)]:
                seconds = opt.fixed_seconds+t/WINDOW*opt.window_ms/1000
                print(seed,label,price,bonus,'bytes',round(x.mean(),2),
                      'below target',round((x<opt.target).mean(),4),
                      'trials M mean/p95/p99',np.round([t.mean()/1e6,*np.quantile(t/1e6,[.95,.99])],3),
                      'projected s/product',round(seconds.mean(),3),round((seconds*x).mean()),flush=True)

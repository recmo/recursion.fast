"""Hypothetical selector targets only. These agreement bounds are unproved."""
from math import ceil
import numpy as np
import grades
import joint
import stopping as selector


def screen(label, domains, marks):
    widths = (16,16,14)
    draws = (13,10,8)
    d = ceil(346112 / np.prod(widths))
    k = (d*16*14+6, d*14+4, d+4)
    assert k == (21734,1362,101)
    layout, layers = [], []
    for n,q,m,b,dim in zip(domains,draws,marks,(77,77,76),k):
        assert n <= 1 << 24
        layers.append(joint.Layer(n,q,m,b,0,*joint.probes(dim,b)))
        mass = (m+20)*((joint.R+n-1)//n)
        ticket = (1895 << (64+40*q-139))//mass**q
        layout.append((n,q,m+20,ticket))
    grades.LAYOUT = tuple(layout)
    selector.LAYERS = tuple(layers)
    selector.TS = joint.wire_thresholds(layers)
    schedule = grades.schedule(1600)
    for i,(_,_,_,t),row in zip(selector.TICKETS,layout,schedule):
        assert min(row)>=229 and ((33 << 51)*t+4440) << 139 <= 295 << min(row)
        selector.TS[i] = t
    # Keep the terminal and non-opening costs fixed. The last row
    # recovers one column, as in the original selector model.
    assert 16824-sum(q*w for q,w in zip((15,12,9),joint.ROWS)) == 8232
    fixed = 8232+16*sum(q*(w-(i==2)) for i,(q,w) in enumerate(zip(draws,widths)))
    opts = dict(grades=schedule,fixed_saving=selector.FIXED-fixed)
    policy = selector.train(100000,401,26,6,35814,400,**opts)
    for seed in (769071,2950122):
        _,size,_,work = selector.evaluate(policy,50000,seed,**opts)
        print(label,seed,'mean bytes',size.mean(),'p99 bytes',np.quantile(size,.99),
              'under 32 KiB',np.mean(size<32768),'mean trials',work.mean(),flush=True)


if __name__ == '__main__':
    screen('balanced',(14155776,4980736,2490368),(48902,3065,228))
    screen('larger middle',(13893632,5373952,2752512),(47815,3269,253))

"""Price an early commitment to all shifted lane projections at the next level."""
from math import ceil
from itertools import product
from canopy import RATE, SCHEDULE, touched
from canopy_rates import binary
from fold_screen import fixed, lengths, payload
from first_eligible import layer


def reads(f):
    # Unroll from output lane 0 backwards, skipping repeated subexpressions.
    seen = {(0,0)}
    for _ in range(f):
        seen = {(lane,shift) for k,j in seen
                for lane,shift in ((2*k+1,j),(2*k,j),(2*k,j+1))}
    return seen


def width(f,g,scalar=16):
    return len(reads(f))*(1<<g)*scalar


def row_cost(f=4,g=4):
    # Only the net cost beyond the fused model. The two Canopy columns
    # consume 64 bytes in both cases. Charge keyed sponge padding and tag.
    for scalar in (16,8,4):
        size = width(f,g,scalar)
        extra = ceil((size+64+38)/136)-ceil(((16<<g)+64+38)/136)
        print(scalar,size,(size-(16<<g))*11,round(extra*(1<<23)/RATE,3))


def screen(folds,scalar):
    # Hold n and effective agreement exponents fixed to isolate row tradeoffs.
    # Extrapolate draws by scaling with log expansion, ignoring new list costs.
    f,g,t = folds
    logs = [x.bit_length()-1 for x in lengths(folds)]
    q = [ceil(q0*(h-k0)/(h-k)) for q0,h,k0,k in
         zip((18,11,9),(23,23,21.585),(15,11,7),logs)]
    a,b,c = q
    n = 1<<23
    best = None
    for d in range(1,19):
        roots = n>>d
        lanes = ceil(roots/(1<<logs[1]))
        bottom = 32*(binary(n,a)-binary(roots,a))
        msg = 32*(touched(roots,a)+lanes+2*logs[1]+1)
        size = (fixed(folds)+a*payload(0,f)+b*(width(f,g,scalar)+32*lanes)
                +c*payload(2,t)+bottom+msg+float(layer(1,n,b)+layer(2,SCHEDULE[2][0],c)))
        row = round(size,1),folds,q,d,lanes
        if best is None or row<best:
            best = row
    return best


if __name__ == '__main__':
    print('scalar bytes, basis row, net bytes for 11 draws, net permutation seconds')
    row_cost()
    for s in (16,8,4):
        print('scalar',s,'4/4/4',screen((4,4,4),s))
        print('best',min(screen(triple,s) for triple in product(range(1,7),repeat=3)
                         if 10<=sum(triple)<=14))

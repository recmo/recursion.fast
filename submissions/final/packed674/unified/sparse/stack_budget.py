"""Static #1053 terminal stack census from the native UniTy002 setup blob."""
from math import ceil
from pathlib import Path
from struct import unpack_from
import sys


def census(blob,linear=None,emit=None):
    magic,n,m = unpack_from('<8sQQ',blob)
    assert (magic,n,m)==(b'UniTy002',2104722,3312)
    start = (m+1)*24
    nc, = unpack_from('<Q',blob,start)
    start += 8+nc*16
    coeff = [unpack_from('<QQ',blob,start-nc*16+j*16) for j in range(nc)]
    masks = bytearray(1<<20)
    const = (1<<20)+65536+2048+1024+21*512+4
    moves = unpack_from('<254Q',blob,start)
    i = start+254*8
    key = total = 0
    from array import array
    used = array("I",[0])*(1<<21)
    while i<len(blob):
        tag = blob[i]
        i += 1
        count = 1
        if tag==254:
            j,count = unpack_from('<BI',blob,i)
            delta = moves[j]
            i += 5
        elif tag==255:
            delta = int.from_bytes(blob[i:i+7],'little')
            i += 7
        else:
            delta = moves[tag]
        total += count
        for _ in range(count):
            key = (key+(delta>>8))% (1<<43)
            y = key>>22
            used[y] += 1
            if emit is not None:
                emit(key,coeff[delta&255])
            if linear is not None:
                x = (key>>2)%(1<<20)
                if linear[0][x] in (12,4):
                    linear[1].setdefault(x,[]).append((y,coeff[delta&255],key&3))
            if y!=const:
                masks[(key>>2)% (1<<20)] |= 1<<(key&3)
    assert total==n and i==len(blob)
    return used,masks


def report(counts):
    y = bytearray(map(bool,counts))
    def region(start,end):
        return sum(y[start:end])
    typed = region(0,17<<14)+region(48<<14,53<<14)
    bits = region(32<<14,45<<14)
    print('non-bit typed',typed,'bits',bits,'dense bit words',ceil(bits/64))
    print('by 16K page',[(i,region(i<<14,(i+1)<<14)) for i in range(64) if region(i<<14,(i+1)<<14)])
    assert sum(y[:1<<20])==typed+bits
    # X is also read by the sponge, independent of matrix support.
    windows = 449*17
    print('matrix X refs',region((1<<20)+65536+3072,(1<<20)+65536+3072+17*512))
    print('states, existing other pages, dense incl padded rows, dense unpadded, dense gap')
    other = typed+ceil(bits/64)+34875+597+windows
    for states in range(6,0,-1):
        dense = other+states*25*2501
        print(states,(98+ceil(states*25*2560/4096))*4096,other+states*25*2560,dense,dense-524288)
    for states in (6,4,3,2):
        def words(trace):
            return (typed+ceil(bits/64)+597+windows+ceil((trace+1)/8)
                    +states*25*128*ceil(((trace+1)//136+1+449)/128))
        lo,hi = -1,278999
        while hi>lo:
            mid=(lo+hi+1)//2
            if words(mid)<=524288:
                lo=mid
            else:
                hi=mid-1
        print(states,'states, max trace at fixed dense typed cost',lo,'cut',278999-lo)


def substitutions(used,rows,cap):
    candidates = []
    for x,r in rows.items():
        if any(o<2 for y,c,o in r):
            continue
        for limb in (0,1):
            # Each coordinate of a linear extension equation is a K equation.
            support = {}
            for y,c,o in r:
                support[y] = support.get(y,0)^c[limb]
            active = {y for y,c in support.items() if c}
            if len(active)>3 or any(support[y]!=1 for y in active):
                continue
            for y in active:
                if y < 17*16384 or 48*16384<=y<53*16384:
                    candidates.append((len(active),used[y],y,sorted(active-{y})))
    pivots = {}
    protected = set()
    fill = 0
    for size,refs,y,rhs in sorted(candidates):
        if refs>cap or y in pivots or y in protected or any(a in pivots for a in rhs):
            continue
        pivots[y] = rhs
        protected.update(rhs)
        fill += refs*(size-2)
    assert protected.isdisjoint(pivots)
    return pivots,fill


if __name__=='__main__':
    blob = Path(sys.argv[1]).read_bytes()
    used,mask = census(blob)
    report(used)
    rows = {}
    census(blob,(mask,rows))
    for cap in (2,4,8):
        pivots,fill = substitutions(used,rows,cap)
        # Within linear rows, combine equal addresses on the additive side.
        # Elsewhere charge every new term, including repeats.
        for r in rows.values():
            if any(o<2 for _,_,o in r):
                continue
            co = {}
            for y,(a,b),_ in r:
                for z in pivots.get(y,[y]):
                    co[z] = co.get(z,0)^a^(b<<64)
            fill -= sum(len(pivots.get(y,[y])) for y,_,_ in r) - sum(map(bool,co.values()))
        print('max refs',cap,'independent XOR substitutions',len(pivots),'net terms <=',fill)
        typed = sum(bool(k) for k in used[:17<<14])+sum(bool(k) for k in used[48<<14:53<<14])
        print('pages for 6/4/3 states', [ceil((typed-len(pivots))/4096)+14+
              ceil(states*25*2560/4096) for states in (6,4,3)])

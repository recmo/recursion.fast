"""Second pass on Q using the two fixed one columns."""
from collections import Counter
from pathlib import Path
from struct import iter_unpack, Struct
import sys


def extra(path, kept, cap):
    gate = 1116161
    one = gate-1+1024+21*512+4
    blob = Path(path).read_bytes()
    # Select rows where one multiplicand has no unknown terms.
    masks = bytearray(1<<20)
    refs = Counter()
    for k,u,v in iter_unpack('<QQQ',blob):
        x,y,o = k>>2&0xfffff,k>>22,k&3
        if y < kept:
            refs[y] += 1
        if y not in (gate,one) and o < 2:
            masks[x] |= 1<<o
    rows = {}
    for k,u,v in iter_unpack('<QQQ',blob):
        x,y,o = k>>2&0xfffff,k>>22,k&3
        if masks[x]!=3:
            rows.setdefault(x,[]).append((y,o,u,v))
    candidates = []
    for x,r in rows.items():
        fixed = 1 if masks[x]&1 else 0
        value = 0
        for y,o,u,v in r:
            if o==fixed:
                assert y in (gate,one)
                value ^= u+(v<<64)
        if value not in (0,1):
            continue
        for limb in (2,3):
            coeff = {}
            for e in r:
                y,o = e[:2]
                if o>=2 or (o!=fixed and value):
                    coeff[y] = coeff.get(y,0)^e[limb]
            terms = sorted((y,c) for y,c in coeff.items() if c)
            for y,c in terms:
                if y < kept and c==1:
                    candidates.append((len(terms),refs[y],y,terms))
    assert cap > 0
    pivots = {}
    protected = set()
    for size,n,y,r in sorted(candidates):
        if size>cap+1 or y in protected or any(j in pivots for j,_ in r):
            continue
        pivots[y] = [(j,c) for j,c in r if j!=y]
        protected.update(j for j,_ in pivots[y])
    assert protected.isdisjoint(pivots)
    return blob,pivots


def mul(a,b):
    if b==1 or not a:
        return a
    if a==1:
        return b
    c=0
    while b:
        if b&1:
            c ^= a
        a = (a<<1) ^ ((1<<64 | 27) if a>>63 else 0)
        b >>= 1
    return c


def materialize(path,kept,cap,dest):
    blob,pivots = extra(path,kept,cap)
    keep = {y:i for i,y in enumerate(y for y in range(kept) if y not in pivots)}
    # The map reconstructs every compressed input, including zero pivots.
    pack = Struct('<QQQ').pack
    inv = bytearray()
    for y in range(kept):
        for j,c in pivots.get(y,[(y,1)]):
            inv.extend(pack(y,keep.get(j,j),c))
    Path(dest+'.inv').write_bytes(inv)
    out = bytearray()
    for k,u,v in iter_unpack('<QQQ',blob):
        y = k>>22
        for j,c in pivots.get(y,[(y,1)]):
            out.extend(pack((keep.get(j,j)<<22) | k%4194304,mul(u,c),mul(v,c)))
    Path(dest).write_bytes(out)
    print(path,cap,len(pivots),len(keep)+2046,len(out)//24,flush=True)
    return len(keep)


if __name__ == '__main__':
    materialize(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])

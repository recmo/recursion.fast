"""Measure raw rowsKG output with the release's two-use elimination."""
import sys
from pathlib import Path
from array import array
from struct import iter_unpack, Struct
from math import ceil

sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'packed674/unified/sparse'))
from stack_budget import substitutions
from eliminate import private


def census(path, size, queries, pi, terms, hits, trace, gate, *, export=False):
    blob = Path(path).read_bytes()
    assert len(blob) == terms * 24 and trace == 1 << 20
    h, a, b, ga, gb, mode, *_ = map(int, path.split('-'))
    assert hits == (2*(a+b) if mode == 2 else 0)
    # For smaller schedules mkLayI halves the twin region. Translate the
    # bit and loop pages to the release addresses for substitutions().
    def col(k):
        y = k >> 22
        if moved and 16<<14 <= y < 48<<14:
            return y+(16<<14)
        return y
    moved = not any(40<<14 <= k>>22 < 44<<14 for k,_,_ in iter_unpack("<QQQ",blob))
    used = array('I',[0])*(1<<21)
    masks = bytearray(1<<20)
    const = (1<<20)+65536+2048+1024+21*512+4
    for k, lo, hi in iter_unpack('<QQQ',blob):
        y = col(k)
        used[y] += 1
        if y != const:
            masks[k>>2 & 0xfffff] |= 1<<(k&3)
    rows = {}
    for k, lo, hi in iter_unpack('<QQQ',blob):
        x = k>>2 & 0xfffff
        if masks[x] in (12,4):
            rows.setdefault(x,[]).append((col(k),(lo,hi),k&3))
    raw = sum(bool(n) for y,n in enumerate(used) if private(y))
    bits = sum(map(bool,used[32<<14:45<<14]))
    assert sum(map(bool,used[:1<<20])) == raw+bits
    pivots, fill = substitutions(used,rows,2)
    keep = {y:i for i,y in enumerate(y for y,n in enumerate(used) if n and private(y) and y not in pivots)}
    if export:
        from struct import pack
        aux = Path('aux').read_bytes()
        def move(y):
            return col(y << 22)
        with open('raw.bin', 'wb') as f:
            f.write(pack('<8sQQ', b'UniTy001', terms, len(aux)//24))
            for src,dest,length in iter_unpack('<QQQ',aux):
                f.write(pack('<QQQ',move(src),move(dest),length))
            for k,u,v in iter_unpack('<QQQ',blob):
                f.write(pack('<QQQ',col(k)<<22 | k%4194304,u,v))
        array('I',keep.keys()).tofile(open('release.keep','wb'))
        with open("release.inv","wb") as inv:
            for y in sorted(set(keep) | set(pivots)):
                for z in pivots.get(y,(y,)):
                    inv.write(pack("<QQQ", y, keep.get(z,z), 1))
    emit = Struct('<QQQ').pack
    reduced = bytearray()

    def term(x, o, y, a, b):
        reduced.extend(emit((keep.get(y,y)<<22) | (x<<2) | o,a,b))

    linear = {x for x,r in rows.items() if all(o>=2 for _,_,o in r)}
    for k,u,v in iter_unpack('<QQQ',blob):
        x = k>>2 & 0xfffff
        if x not in linear:
            y = col(k)
            for z in pivots.get(y,(y,)):
                term(x,k&3,z,u,v)
    for x,r in rows.items():
        if any(o<2 for y,c,o in r):
            continue
        coeff = {}
        for y,(u,v),_ in r:
            for z in pivots.get(y,(y,)):
                coeff[z] = coeff.get(z,0)^u^(v<<64)
                fill -= 1
        fill += sum(map(bool,coeff.values()))
        for z,c in coeff.items():
            if c:
                term(x,2,z,c%(1<<64),c>>64)
    assert len(reduced) == 24*(terms+fill)
    Path(path+'.reduced').write_bytes(reduced)
    kept = raw-len(pivots)
    if mode == 0:
        assert (kept,terms+fill) == (245799,1988475)
    # PrivateLayout redirects 98 inputs and needs 974 E2 products.
    typed = kept+2046
    blocks = size//136 + 1
    states = (blocks+450)*150
    padded = ceil((blocks+450)/128)*128*150
    file = size-1+pi+16+597*8
    pages = ceil(typed/4096)+ceil(padded/4096)+ceil((size//8+597)/4096)+3+2
    dense = ceil((typed+states+size//8+597+450*17+ceil(bits/64))/4096)
    print(path,queries,pi,file,size-1,blocks,raw,kept,typed,bits,terms+fill,states,padded,pages,dense,flush=True)


if __name__ == '__main__':
    for line in sys.stdin:
        path,*fields = line.split()
        census(path,*map(int,fields))

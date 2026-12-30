"""Compile fixed 7/6 matrix templates from three offline generator runs."""
from pathlib import Path
from struct import iter_unpack, pack
from collections import Counter
import ast

constants=ast.literal_eval(Path("cw").read_text())
def mul(a,b):
    v=0
    while b:
        if b&1:
            v^=a
        a<<=1
        if a>>64:
            a^=(1<<64)+27
        b>>=1
    return v

def variables(root):
    blob=(root/'chains').read_bytes()
    coeff=list(x[0] for x in iter_unpack('<Q',blob))
    moves=[]
    for base,h,n in [(0,22,31),(7,20,20)]:
        per=128//h
        for i in range(n):
            pos=(base+i//per)*32
            x=int.from_bytes(blob[pos:pos+16],'little')>>(i%per*h) & ((1<<h)-1)
            coeff.append(x)
            for bit in range(0,h-6,2):
                moves.extend([4*((x>>bit)&3)]*4)
            cap=x>>(h-6)
            moves.extend([4*(cap%16)+73*(cap//16)]*4)
            w=x
            ws=[]
            for c,d in constants:
                ws.append(mul(w,d))
                w=mul(w,w^c)
            bs=[1]
            for a in ws[:3 if not base else 9]:
                bs.extend([mul(b,a) for b in bs])
            if not base:
                coeff.extend(1^a for a in ws[:15])
                coeff.extend(mul(ws[15],b) for b in bs[:7])
            else:
                coeff.extend(bs)
                coeff.extend(mul(ws[9],b) for b in bs[:6])
    return coeff,moves

def compile_plan(left,right,name):
    (c0,m0),(c1,m1)=variables(left),variables(right)
    third=Path("fixture2")
    c2,_=variables(third)
    index={pair:i for i,pair in enumerate(zip(c0,c1,c2))}
    # Repeated constant ones and x = basis[1] are the only aliases.
    assert len(index)==len(c0)-39
    for i in range(20):
        start=44+31*23+519*i
        assert index[(c0[start],c1[start],c2[start])] == start+2
    plan=bytearray()
    unknown=Counter()
    routes=0
    def terms(root):
        return iter_unpack('<QQQ',(root/name).read_bytes())
    for i,(a,b,d) in enumerate(zip(terms(left),terms(right),terms(third),strict=True)):
        if a==b:
            assert d==a
            continue
        if name=="release.inv":
            assert a[0]==b[0] and a[1]-m0[routes]==b[1]-m1[routes] and a[2]==b[2]==1
            plan.extend(pack("<IIQ",3*i+1,0x80000000+routes,a[1]-m0[routes]))
            routes+=1
            continue
        if a[0]!=b[0]:
            assert a[1:]==b[1:] and a[0]-(m0[routes]<<22)==b[0]-(m1[routes]<<22),(i,a,b,routes)
            plan.extend(pack('<IIQ',3*i,0x80000000+routes,a[0]-(m0[routes]<<22)))
            routes+=1
        for j in (1,2):
            pair=a[j],b[j],d[j]
            if pair[0]!=pair[1]:
                if pair not in index:
                    unknown[pair]+=1
                else:
                    plan.extend(pack('<IIQ',3*i+j,index[pair],0))
    print(name,len(plan)//16,routes,len(c0),len(index),len(unknown),unknown.most_common(5))
    assert routes==(0 if name.startswith("reduce") else len(m0)) and not unknown
    if name.endswith(".bin"):
        assert len(plan)//16 == (24518 if name=="raw.bin" else 32812)
    Path(name+'.plan').write_bytes(plan)

if __name__=='__main__':
    a,b=Path('fixture0'),Path('fixture1')
    assert (a/'public.keep').read_bytes()==(b/'public.keep').read_bytes()
    for name in ["raw.bin","public.bin","reduce0.inv","reduce1.inv","release.inv"]:
        compile_plan(a,b,name)

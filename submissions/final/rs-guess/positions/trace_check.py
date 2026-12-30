"""Test the signed-stream projection on a real intermediate oracle replay."""
from pathlib import Path
from struct import iter_unpack, pack
from subprocess import check_output,run
import sys
from linear import mul

base=Path(sys.argv[1]).resolve()
source=base/'matrix/20-31-20-20-20-2.reduced'
trace=b'T'+(base/'76/joint.trace').read_bytes()
assert len(trace)==277144
lo=1<<20
gate=1116161
one=gate-1+1024+21*512+4
size=len(trace)//8
k=188733
for i,cap in enumerate((4,4)):
    dest=f"real{i}"
    m,_=map(int,check_output(["./reduce",source,"0",str(k),str(cap),dest]).split())
    run(["./check",source,dest,str(k)],check=True)
    source=dest
    k=m
    print("typed",k+2046)
n,terms=map(int,check_output(['./reduce',source,str(lo),str(size),'1','trace']).split())
run(['./check',source,'trace',str(size),str(lo)],check=True)
original=[x for x, in iter_unpack('<Q',trace)]
# A packed word always occurs at least once with coefficient one.
# Never infer the substitution from equality of fixture values.
entries=list(iter_unpack('<QQQ',Path('trace.inv').read_bytes()))
packed={gate:1,one:1}
for y,z,c in entries:
    if c==1 and lo<=z<lo+n:
        packed[z]=original[y-lo]
assert len(packed)==n+2
restored=[0]*size
for y,z,c in entries:
    restored[y-lo]^=mul(packed[z],c)
assert b''.join(pack('<Q',x) for x in restored)==trace
print(size,n,size-n,terms)
Path('compact.bin').write_bytes(b''.join(pack('<Q',packed[z]) for z in range(lo,lo+n)))

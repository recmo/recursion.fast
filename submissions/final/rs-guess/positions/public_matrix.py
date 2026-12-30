"""Regenerate the public matrix from the signed 7/6 trace and run two eliminations."""
from array import array
from pathlib import Path
from struct import pack
import os
import subprocess
import sys
import time
from census import census

here=Path(__file__).resolve().parent
start=time.monotonic()
data=Path(sys.argv[1]).read_bytes()
length=int.from_bytes(data[:8],'little')
pi=data[8:8+length]
at=8+length
count=int.from_bytes(data[at:at+8],'little')
at+=8
tr=[]
for i in range(count):
    n=int.from_bytes(data[at:at+8],'little')
    at+=8
    tr.append((data[at:at+n],data[at+n:at+n+32]))
    at+=n+32
assert at+597*8==len(data)
chain=bytearray()
if sys.argv[2:]==['--final']:
    wire=int.from_bytes(pi[-59:],'little')
    cursor=0
    for level,n in enumerate([7,4]):
        x=(wire>>(236*level))%2**236
        digest=((x%2**172)+((x>>172)<<192)).to_bytes(32,'little')
        chain.extend(digest)
        for _ in range(n-1):
            q,d=tr[cursor]
            assert q==digest
            chain.extend(d)
            digest=d
            cursor+=1
else:
    assert length==161872 and count==1624
    wire=0
    for level,(j,n) in enumerate([(1151,7),(1451,4)]):
        x=int.from_bytes(tr[j][1],'little')
        assert (x>>172)&0xfffff==0
        wire |= ((x&((1<<172)-1)) | ((x>>192)<<172)) << (236*level)
        for k in range(n):
            if k:
                assert tr[j+k][0]==tr[j+k-1][1]
            chain.extend(tr[j+k][1])
Path('chains').write_bytes(chain)
Path('reveal').write_bytes(wire.to_bytes(59,'little'))
name='20-31-20-20-20-2'
env=dict(os.environ,WHIR_CHAINS='chains',WHIR_REVEAL='reveal',WHIR_AUX='aux')
line=subprocess.check_output(['lean','-j1','-s524288','--run',here/'Generate.lean',name],env=env,text=True)
print(line,flush=True)
label,*fields=line.split()
assert label==name
census(name,*map(int,fields),export=True)
def indices(path):
    v=array('I')
    v.frombytes(Path(path).read_bytes())
    return v
keep=indices('release.keep')
src=name+'.reduced'
for i in range(2):
    target=f'reduce{i}'
    count,terms=map(int,subprocess.check_output(['./reduce',src,'0',str(len(keep)),'4',target]).split())
    subprocess.run(['./check',src,target,str(len(keep))],check=True)
    keep=array('I',(keep[j] for j in indices(target+'.keep')))
    assert count==len(keep)
    src=target
    print(i,count,terms,flush=True)
assert len(keep)<=152555
Path('public.keep').write_bytes(keep.tobytes())
Path('public.bin').write_bytes(pack('<8sQQ',b'UniTy001',terms,0)+Path(src).read_bytes())
print('matrix seconds',time.monotonic()-start,flush=True)

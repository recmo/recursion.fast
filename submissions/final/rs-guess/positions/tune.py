"""Reproduce the verifier-oriented screen from a staged certificate tree."""
from pathlib import Path
from subprocess import run, check_output
import csv
import sys
from math import ceil, isqrt

from search import jl, witness

here = Path(__file__).resolve().parent
profiles = [
    (22,20,6,31,20), (22,22,5,31,18), (23,22,6,27,17), (24,22,6,24,17),
    (24,24,5,24,15), (26,26,6,20,13), (26,26,5,20,14), (22,20,7,31,18),
    (22,22,6,30,17),(23,20,6,27,20),(22,22,6,31,17)
]

def round_data(h,k,r,q,limit):
    n,d=2**h,2**k+r-1
    for A in range(isqrt(n*(d+1))+r+1,n,25):
        if jl(n,A-r,d)>limit: continue
        w=witness(n,d,A-r+1)
        if w:
            g=next(i for i in range(129) if 2048*(A-1)**q*2**128<=1895*n**q*2**i)
            return g,(A,*w)
    raise ValueError((h,k,r,q))

def shapes():
    proofs=[]
    for h0,h,r,a,b in profiles:
        ga,(u,m,d,v)=round_data(h0,15,7,a,708)
        gb,second=round_data(h,15-r,r,b,60640//33)
        assert m==512 and max(ga,gb)<=24
        c=f'⟨{h},{a},{b},{ga},{gb},true,{h0},{r}⟩'
        args=' '.join(map(str,(u,d,v,*second)))
        proofs.append(f'example : Trial.admissible {c} {args} = true := by decide +kernel')
        yield f'{h}-{a}-{b}-{ga}-{gb}-2-{h0}-{r}'
    Path('Admission.lean').write_text((here/'Tune.lean').read_text()+'\n'+'\n'.join(proofs)+'\n')

def execute(*args,**kw):
    run(args,check=True,**kw)

def build(names):
    for f in ('check','reduce','kernels'):
        execute('g++','-O3','-mpclmul','-std=c++20',here/(f+'.cpp'),'-o',f)
    with open('sizes','w') as stream:
        execute('lean','-j1','-s524288','--run',here/'Generate.lean',*names,stdout=stream)
    with open('sizes') as inp, open('allresults','w') as out:
        execute(sys.executable,'-B',here/'census.py',stdin=inp,stdout=out)

def measure(line):
    name,*values=line.split()
    q,pi,file,tr,blocks,raw,kept,release,bits,nterms,*_=map(int,values)
    h,a,b,g,f,_,h0,r=map(int,name.split('-'))
    draws=ceil(a/(128//h0))+ceil(b/(128//h))
    work=sum(2**j*((32+w)//136+1)+2*((2**j-2**(6-j%2))//3)+2**powbits
             for j,w,powbits in [(h0,776,g),(h,16<<r,f)])
    src=name+'.reduced'
    stream=(tr+1)//8
    for i,cap in enumerate((4,4,16,64,1)):
        lo,n=(0,kept) if i<4 else (1<<20,stream)
        dest=f'pass{i}'
        count,terms=map(int,check_output(['./reduce',src,str(lo),str(n),str(cap),dest]).split())
        execute('./check',src,dest,str(n),str(lo))
        if i<4: kept=count
        else: stream=count
        if i==1: twice=kept+2046
        if i==2: thrice=kept+2046
        src=dest
    _,nn,p,v=check_output(['./kernels',src]).split()
    assert int(nn)==terms
    typed=kept+2046
    stride=8*ceil((blocks+451)/8)
    base=stream+597+450*17+4096+typed
    total=base+150*stride
    return dict(shape=name,qV_child=q,pi=pi,trace=tr,blocks=blocks,release=release,
                pass2=twice,pass3=thrice,pass4=typed,stream=stream,terms=terms,
                forward_ms=p.decode(),transpose_ms=v.decode(),stride=stride,
                dense_words=total,pages=ceil(total/4096),gap=total-524288,
                five_gap=base+125*stride-524288,extra_queries=draws-2,
                public_bytes=ceil((512-g-f)/8),modeled_perms=work)

if __name__=='__main__':
    names=list(shapes())
    if '--resume' not in sys.argv: build(names)
    execute('lean','-j1','-s524288','Admission.lean')
    with open('tuned.csv','w') as out:
        for i,(name,line) in enumerate(zip(names,Path('allresults').read_text().splitlines(),strict=True)):
            assert line.split()[0]==name
            row=measure(line)
            if not i:
                writer=csv.DictWriter(out,fieldnames=row,lineterminator='\n')
                writer.writeheader()
            writer.writerow(row)
            out.flush()
            print(row,flush=True)

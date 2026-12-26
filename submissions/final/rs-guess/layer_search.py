"""Fit shortened L0/L1/L2 width covers. Run inside rs-guess with scipy available."""
import argparse
from fractions import Fraction as F
import json
from math import ceil, comb
from pathlib import Path
import subprocess

import check as c
import fit as lp
import column_trials
from joint import K

# #1128 publishes the trials in its Lean sources. Recompute all log bounds
# for our degrees. No code from the reference submission is executed.
REF = '4b7ec16e9be0b6dc705023800aac6b3ccdc8a71c'


def pool(i):
    path = f'submissions/final/lean/PackedBandLayer{i}.lean'
    return subprocess.check_output(['git','show',f'{REF}:{path}'],text=True).splitlines()


def configure(i,n):
    k = K[i]
    lp.k = c.k = k
    lp.d = c.d = k-1
    lp.n = c.n = n
    lp.trials = column_trials.make(k,pool(i))
    assert all(t>=3 and a>=0 and b<=0 and v>=0 and price>=3*c.S//2
               for t,_,a,b,v,price,_,_ in lp.trials)


def regions(i,n,m,bits):
    k = K[i]
    f,t,d = [(5,10,3*k),(5,7,5*k),(4,5,2*k)][i]
    h1 = [2*k,49*k//20,8*k//5][i]
    def loss(p):
        return ceil((F(p**p,(p+1)**(p+1))+F(1,k))*10**6)
    a,b = loss(f-1),loss(t-1)
    h2 = d
    while a*d**(t-f)>b*h2**(t-f):
        h2+=1
    if i == 0:
        h2=max(h2, 366*k//100)
    cap = ceil(F(n*k,m))
    assert k<h1<h2<cap<=n
    for low,high,eps in [(k,h1,a),(h1,h2,a),(h2,n,b)]:
        keep = ((1<<bits)+1)*low**f*max(low,d)**(t-f)//cap**t
        yield keep,eps,high


def checked(row,m,N,e,W):
    H,B,J,lo,hi,terms = row
    if not (terms and H<=0<=B and J>=0 and 0<=lo<hi<=c.G):
        return False
    tests = [(lp.trials[j][0],w,*lp.trials[j][2:]) for j,w in terms]
    if not all(t<=N and w>0 for t,w,*_ in tests):
        return False
    # Match the generated Lean band's integer fee, including upward rounding.
    charge=0
    for t,w,a,b,v,K0,lx,lu in tests:
        fee=ceil(K0*(F(t*c.k*e,10**6)+F(m*comb(t,2),N)))
        charge+=w*(264*c.S-lu*c.n-lx*(t-1)*c.k+fee)
    D=(m*c.S**2-J*W*c.S-H*c.k*c.S-B*c.S*(c.d+F(m-c.d,N))-charge)//c.n
    if D<0:
        return False
    for pre,j,end in ((False,0,hi),(True,lo,c.G)):
        while j<end:
            score=sum(c.score(j,pre,test,3*c.S//2) for test in tests)
            step=(D+J*c.S*pre+B*c.S*j*j//c.G**2+score)//((c.S-H*pre)*(c.S//c.G))
            if step<=j:
                return False
            j=step
    return True


def cover(m,N,e,W):
    def solve(lo,hi,depth):
        cost,row=lp.fit(lo,hi,m,N,e/1e6,width=W)
        H,B,J,_,_,terms=row
        if cost<m:
            for share in (.5,.25,.75):
                factor=1+share*(m/cost-1)
                candidate=[*(round(factor*x) for x in (H,B,J)),lo,hi,
                           [[j,round(w*factor)] for j,w in terms if round(w*factor)>0]]
                if checked(candidate,m,N,e,W):
                    return [candidate]
        if depth>=13:
            raise ValueError(f'no cover at {lo}/{c.G}, sampled cost {cost:.2f}')
        mid=(lo+hi)//2
        return solve(lo,mid,depth+1)+solve(mid,hi,depth+1)
    rows=solve(0,c.G,0)
    assert rows[0][3]==0 and rows[-1][4]==c.G
    assert all(x[4]==y[3] for x,y in zip(rows,rows[1:]))
    return rows


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('layer',type=int,choices=(0,1,2))
    p.add_argument('n',type=int)
    p.add_argument('m',type=int)
    p.add_argument('bits',type=int)
    p.add_argument('output',type=Path)
    opt=p.parse_args()
    configure(opt.layer,opt.n)
    result=[]
    for args in regions(opt.layer,opt.n,opt.m,opt.bits):
        rows=cover(opt.m,*args)
        print(args,len(rows),flush=True)
        result.append(rows)
    if sum(map(len,result))>256:
        raise ValueError('union exceeds the 264-bit band budget')
    opt.output.write_text(json.dumps(dict(layer=opt.layer,n=opt.n,m=opt.m,bits=opt.bits,rows=result))+'\n')

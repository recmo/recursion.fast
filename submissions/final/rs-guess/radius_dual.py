"""Directed checks for splitting pair selection from late decisions."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb,isqrt
from pathlib import Path
import json

from radius_blend import U,log,up
from radius_lift import n,N,D,stats,chord,refined_chain


@lru_cache(120000)
def first(i,x):
    val=D
    for bit in bin(i)[2:]:
        val=up(val*val,D)
        if bit=='1':
            val=up(val*(D-x),D)
    return D-val


def check(row,cases):
    g,k,L,rows=row
    m=k+g
    assert 0<k<m<n and L>=1 and len(cases)<=48
    cap=49+L*log(n*k,m*m)//U
    assert cap>=48 and N>m and (n*(N*k+m))**L*N < 2**cap*(N*m*m)**L
    a=k*D//m
    def noise(i):
        v=up(D**2*(m+8*k),4*m*L)
        if i>=3:
            v=min(v,up(D**2*(i+12),4*i*L))
        return v

    @lru_cache(None)
    def trial(t,f,z,q0,w):
        assert 3<=t<=20000 and 0<z<=f and w>0
        W=k//w
        assert 2<=W<=k
        q=min(Q(94,100),Q(q0*t*m,100*n))
        r=min(Q(3,4),Q(z,t))
        r0=min(Q(3,4),Q(f,t))
        assert 0<q<1
        P=-log(W,2**64)
        F=log(2**64,k+W)
        theta=(log(2**64,W)-15*U)//49
        assert 0<theta<U
        def price(x,wt):
            u,v=x.numerator,x.denominator
            norm=v**t-(v-u)**(t-1)*(v+(t-1)*u)
            return F+log(wt*q.numerator*u*u*(v-u)**(t-2),100*(q.denominator-q.numerator)*norm)
        A=price(r,52)
        A0=price(r0,48)
        ratio=(1-r)/(1-r0)
        gain=log(ratio.numerator,ratio.denominator)
        u,v=r.numerator,r.denominator
        beta=chord(k,g,-log(v-u,u),theta,cases,True)
        cb=F+log(u,v-u)-beta
        ca=P-F
        assert min(A,cb,ca,beta)>0 and gain>=0
        assert F+5*U+beta+cb+ca<160*U
        fee=n*log(q.denominator-q.numerator,q.denominator)-P*(t-1)*k-8*t*U-280*U+t*log(1,n*t+1)
        fee-=up(160*U*m*comb(t,2),N)
        return A,A0,gain,beta,cb,ca,fee*D//(t*m)

    def verify(c,b,mix,p,y,h,l):
        assert min(p,y,h,l)>=0 and c>0
        assert b>c or (b==0 and not mix and l==0)
        terms=[]
        prefix=min(c,max(1,b//3))
        times={0}
        for t,f,z,q0,w,weight in mix:
            assert weight>0 and (t<=c or t>=b)
            terms.append((t,weight,*trial(t,f,z,q0,w)))
            times.add(t)
        grid=set(times)
        if terms:
            grid.update([prefix,c,b])
        i=0
        while i<max(times):
            grid.add(i)
            i+=max(1,i//50)
        grid=sorted(x for x in grid if x<=max(times))
        ranges=[(i,j,noise(i)) for i,j in zip(grid,grid[1:])]

        def cover(lo,hi):
            H=stats(c,lo)[0]
            B,db=stats(b,hi)[1],stats(b,lo)[2]
            score=(p*(m*D*D//(n*hi)-D)+y*(lo-up(k*D,m))
                   +h*(H-up(k*D,m))+l*(a-B))*U
            gains={}
            s=r=0
            for i,j,var in ranges:
                diff=H-stats(j,hi)[1] if j<=c else stats(i,lo)[0]-B if i>=b else 0
                s+=(j-i)*((diff-isqrt(diff*diff+var)-1)//2)
                if j<=prefix:
                    r=s
                else:
                    diff=first(i,lo)-B
                    r+=(j-i)*(a+(diff-isqrt(diff*diff+var)-1)//2)
                if j in times:
                    gains[j]=(s,r)
            for t,weight,A,A0,gain,beta,cb,ca,fee in terms:
                hit,_,d=stats(t,lo)
                x=t*d if t<=c else b*db+(t-c-1)*a-(b-c-1)*B
                x=(x+gains[t][0])//t
                forced=x if t<=prefix else (prefix*stats(prefix,lo)[2]+gains[t][1])//t
                pair=A*hit*D//(hi*t)
                other=A0*hit*D//(hi*t) if A0>=0 else A0*D if not lo else A0*stats(t,hi)[1]*D//(lo*t)
                score+=weight*(max(pair,other+gain*d*D//hi)+beta*d+cb*x+ca*forced+fee)
            if score>0:return 1
            assert hi>lo+1,(g,c,b,lo,score)
            mid=(lo+hi)//2
            return cover(lo,mid)+cover(mid,hi)
        return cover(0,D)

    prev,cells=1,0
    for r in rows:
        cells+=verify(prev,*r)
        prev=r[0]
    assert prev==0
    trials=trial.cache_info().currsize
    print(g,k,cap,trials,cells,flush=True)
    return cap,trials


def extend(base):
    cases=list(base)
    total=0
    for row in json.loads(Path(__file__).with_suffix('.json').read_text()):
        cap,trials=check(row,base)
        cases.append((*row[:2],cap))
        total+=trials
        stats.cache_clear()
        first.cache_clear()
    assert len(cases)==48 and total==251
    return tuple(cases)


if __name__=='__main__':
    base=refined_chain()
    extended=extend(base)
    for W in (2,3104):
        theta=(log(2**64,W)-15*U)//49
        for rate in (1,2,4,8):
            R=-log(1000-rate,rate)
            for loss in (0,5000,14000):
                print(W,rate,loss,*(10000*chord(24838,38162,R,theta,cases,True,loss)//U
                                     for cases in (base,extended)))

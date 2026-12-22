"""Size distribution with independent uniform draws and a local search time sensitivity."""
from collections import defaultdict
from functools import cache
from math import comb, log1p
from random import Random
from statistics import median
from model import read
from bands import screen

def convolve(a,b):
    out=defaultdict(float)
    items=sorted(b.items(),key=lambda z:-z[1])
    for i,x in a.items():
        for j,y in items:
            if x*y<1e-17: break
            out[i+j]+=x*y
    return dict(out)

def tree(widths,q):
    # A unary node sends one sibling. A binary node sends neither child.
    @cache
    def dist(d,k):
        if d==len(widths): return {0:1.}
        out=defaultdict(float)
        for i,x in dist(d+1,k).items():
            out[i+widths[d]]+=x*2/2**k
        for j in range(1,k//2+1):
            p=comb(k,j)*(1 if j*2==k else 2)/2**k
            for i,x in convolve(dist(d+1,j),dist(d+1,k-j)).items():
                out[i]+=p*x
        return {i:x for i,x in out.items() if x>1e-14}
    ans=dist(0,q)
    assert abs(sum(ans.values())-1)<1e-8
    return ans

def best(dist,k):
    total=sum(dist.values())
    tail=1.
    for i,x in sorted(dist.items()):
        new=max(0.,tail-x/total)
        yield i,tail**k-new**k
        tail=new

def quantile(dist,p):
    for i,x in sorted(dist.items()):
        p-=x
        if p<=0: return i

def threshold(widths):
    delta=sum(({31:1,30:8,29:39}[w]-1)*2**(24-j) for j,w in enumerate(widths))
    assert (2**25+delta)**22<=2*2**(25*22)
    T=1895*2**(64+25*22)//(2048*(1055113+delta-1)**22*2**128)
    P=33*2**51*T+4440
    for d,w in enumerate(widths,1):
        if w==31: continue
        den=32*2**d
        L=sum((33*5*x+den-1)//den+4440 for x in (2**56*T,4*P))
        assert 2**139*L<=(1895-2)*2**(8*w)
    print('L0',delta,T,round(2**64/T))
    return T

rates=read('search-rates.csv')
def rate(n):
    return median(int(x['calls_per_s']) for x in rates if int(x['query_bytes'])==n)

def time_cost(T,tries):
    rng=Random(674)
    scales=[-1/log1p(-p)/rate(n) for p,n in zip([T/2**64,2**-19,2**-21],[136,136,40])]
    times=sorted(sum(rng.expovariate(1)*s for s,k in zip(scales,tries) for _ in range(k))
                 for _ in range(50000))
    return [round(times[i],3) for i in [25000,47500,49500]]

if __name__=='__main__':
    screen()
    upper=[tree([32]*22,14),tree([32]*21,10)]
    for count in (12,14,16):
        widths=[31]*count+[30]*2+[29]*(23-count)
        T=threshold(widths)
        lower=tree(widths,22)
        for tries in [(1,1,1),(4,3,1),(8,4,2)]:
            # Charge all rows even if positions repeat.
            D={9638+2*592+46*256:1.}
            for a,k in zip([lower]+upper,tries):
                D=convolve(D,dict(best(a,k)))
            print(tries,round(sum(i*x for i,x in D.items())),
                  [quantile(D,p) for p in (.1,.5,.9,.95)],
                  [round(sum(x for i,x in D.items() if i+b<48786),4) for b in (0,128,256,512)],
                  time_cost(T,tries))

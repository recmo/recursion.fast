"""Screen #674 packed BEEP variants. No Lean certificate or end-to-end timings."""
from math import ceil,log2,log1p,factorial
from statistics import median
from random import Random
from functools import cache
from fractions import Fraction
from model import read,rate,service
from bands import witnesses
from bisect import bisect_left

measure=read('sweep.csv')
speed=median(int(x['calls_per_s']) for x in read('search-rates.csv') if x['query_bytes']=='40')
rng=Random(674)
runs=30000
# Widths are indexed from the root. Short leaves stop one level earlier.
def labels(n,q,widths):
    h=len(widths)
    extra=2*n-2**h
    prefix=[0]
    for w in widths: prefix.append(prefix[-1]+w)
    a=[]
    for _ in range(runs):
        leaves=sorted(set(rng.randrange(n) for _ in range(q)))
        total=prev=0
        for j,i in enumerate(leaves):
            short=i>=extra
            v=2*i-extra if short else i
            total+=prefix[h-short]
            if j:
                l=h-(prev^v).bit_length()
                total-=prefix[l]+2*widths[l]
            prev=v
        a.append(total)
    return sorted(a)

@cache
def level(i,units,q,a,b):
    n=units*2**(17 if i==2 else 18)
    h=(n-1).bit_length()
    d,p,keep,e,bits=[(32773,8,18 if units>16 else 19,44,65),
                     (2051,4,23,83,66),(131,3,22,114,70)][i]
    A=witnesses(i)(h,d,2**keep,e,rows=n)
    assert Fraction(p,p+1)**(p+1)/p+Fraction(1,d+1)<=Fraction(e,1000)
    r=(n*(d+1)+A-1)//A
    assert 2**keep*r**(p+1)<=(2**bits+1)*(d+1)**(p+1)
    assert (2**(15+bits))**2*(d+6)**4*2**168<=2**512
    widths=[31]*(h-a)+[30]*(a-b)+[29]*b
    delta=sum(({31:0,30:7,29:38}[w])*2**(h-j) for j,w in enumerate(widths,1))
    # Multiply-high on independent 40-bit words, rounding upward per position.
    bad=(A+20+delta)*ceil(2**40/n)
    T=2**(64+40*q)//(2**130*bad**q)
    assert 0<T<2**64 and (n+delta)**q<=2*n**q
    for j,w in enumerate(widths,1):
        if w==31: continue
        C={30:8,29:39}[w]
        den=factorial(2*C)*2**(8*w*C)
        num=2**(241*C)
        assert num*2**30<=den and C*num*2**19<=den-num
        assert all(8*num*factorial(2*k)*2**(8*w*k)<=den*2**(241*k) for k in range(C))
        # Up to six 40-bit positions per continuation. Twice uniform load.
        P=33*2**51*T+4440
        div=32*2**j
        L=sum((33*12*x+div-1)//div+4440 for x in (2**56*T,4*P))
        assert 2**139*L<=1893*2**(8*w)
    enc=median(float(x['random_s']) for x in measure if x['level']==f'L{i}' and int(x['rows'])==n)
    cost=enc+n/4/rate(16)
    credit=service(25 if i==0 else 24,256,True)-n/rate(261)-(n-1)/rate(69)
    print('level',i,units,q,'A, delta, T, bits',A,delta,T,round(64-log2(T),2),flush=True)
    return labels(n,q,widths),T,cost,credit

def fixed_bytes(shape, four=True):
    # Hold the historical non-BEEP transcript fixed, even the removed fold.
    # A known aggregate claim requires r-1 extra sums for r-way packing.
    return (9638+2*592+(592+48 if four else 768+16)
            +sum(s[1]*w for s,w in zip(shape,[256,256,240])))

def show(shape,tries):
    parts=[level(i,*s) for i,s in enumerate(shape)]
    fixed=fixed_bytes(shape)
    sizes=[fixed]*runs
    times=[0.]*runs
    for (paths,T,_,_),k in zip(parts,tries):
        for j in range(runs):
            sizes[j]+=paths[min(runs-1,int((1-rng.random()**(1/k))*runs))]
            times[j]+=rng.gammavariate(k,1)/(-log1p(-T/2**64)*speed)
    sizes.sort()
    times.sort()
    cost=sum(x[2] for x in parts)
    credit=sum(x[3] for x in parts)
    p95=times[int(.95*runs)]
    base=13.694649+cost-credit/2
    print('hits',tries,'size p50/p95',sizes[runs//2],sizes[int(.95*runs)],
          'P(<47k)',round(bisect_left(sizes,47000)/runs,3),
          'cost,credit,search95,base+search95,transfer',*[round(x,3) for x in
          (cost,credit,p95,base+p95,(13.694649+cost+p95-15)/credit)],flush=True)

if __name__=='__main__':
    for s,ks in [
        ([(16,22,8,4),(16,14,4,0),(16,10,0,0)],[(8,5,2),(16,10,4)]),
        ([(16,21,5,2),(16,14,4,0),(18,10,2,0)],[(1,6,4)]),
        ([(20,21,6,3),(12,14,3,0),(18,10,2,0)],[(3,3,3),(5,4,4)]),
        ([(20,21,6,3),(16,14,4,0),(18,10,2,0)],[(3,6,4),(5,10,5)])]:
        for k in ks: show(s,k)

def capped(shape,budgets):
    # Complete the predetermined search range. If empty, continue to first success.
    fixed=fixed_bytes(shape)
    sizes=[fixed]*runs
    calls=[0]*runs
    base=13.694649
    for i,(s,budget) in enumerate(zip(shape,budgets)):
        paths,T,cost,credit=level(i,*s)
        base+=cost-credit/2
        scale=-1/log1p(-T/2**64)
        for j in range(runs):
            hit=1+int(rng.expovariate(1)*scale)
            calls[j]+=max(hit,budget)
            best=paths[rng.randrange(runs)]
            while hit<budget:
                hit+=1+int(rng.expovariate(1)*scale)
                if hit<=budget: best=min(best,paths[rng.randrange(runs)])
            sizes[j]+=best
    sizes.sort()
    calls.sort()
    print('budget',budgets,'size',*[sizes[int(runs*p)] for p in (.1,.5,.95)],
          'P(<46k)',round(bisect_left(sizes,46000)/runs,3),
          'P(<46k) paired',round(bisect_left(sizes,46000-144)/runs,3),
          'secure sensitivity',*[round(base+calls[int(runs*p)]/speed,3) for p in (.5,.95,.99,.999)])
if __name__=='__main__':
    for budget in [(14000000,10000000,6000000),(16000000,12000000,8000000)]:
        capped([(20,21,6,3),(12,14,3,0),(18,10,2,0)],budget)
    capped([(16,22,8,4),(16,14,4,0),(16,10,0,0)],(16000000,10000000,14000000))

"""Shortening chords and auxiliary certificates for Radius.md."""
from pathlib import Path
from functools import lru_cache
from math import comb,isqrt
from fractions import Fraction as Q
import json
from radius_arithmetic import log,U,up
n=12582912
D=10**14
N=2**48
choose=lru_cache(None)(lambda m,k:log(comb(m,k)))

@lru_cache(None)
def tilt_gain(k,j,theta):
    H=k*U-theta*j
    return ((U-theta)*k*log(k*U,H)+theta*(k-j)*log((k-j)*U,H))//U

def chord(k,g,R,theta,cases,tilt=False,loss=0):
    """Slope on excess counts through g, with base log odds bounded above by R."""
    assert loss>=0
    good=[(h,j,b) for h,j,b in cases if j<k and h<g]
    low=0
    slope=10*U
    for high in sorted({h for h,_,_ in good}|{g}):
        old=choose(k+high,k)
        best=old
        for h,j,b in good:
            if h>low or theta*(choose(k,j)-j*R-b*U)<(U-theta)*555*U:
                continue
            short=choose(k+high,k-j)-j*R-b*U
            gain=tilt_gain(k,j,theta) if tilt else 0
            best=max(best,((U-theta)*(old-555*U)+theta*short)//U+gain)
        slope=min(slope,(best+loss*U)//high)
        low=high
    return slope

def power_bounds(n,z):
    """Directed powers of 1-z/D in units of 1/D."""
    lo=hi=D
    for bit in bin(n)[2:]:
        lo,hi=lo*lo//D,up(hi*hi,D)
        if bit=='1':
            lo,hi=lo*(D-z)//D,up(hi*(D-z),D)
    return lo,hi


def lower_power(n,z):
    """Match RadiusAuxFloor.lower. The discarded bits cost at most n units."""
    assert 0<=n<32768 and 0<=z<=D
    x=D-z
    if n==0:return D
    a=x
    for bit in bin(n)[3:]:
        a=a*a//D
        if bit=='1':
            a=a*x//D
    return a


@lru_cache(120000)
def endpoint(t,z):
    """p, s and p_(n-1) at frequency z/D, n=t-1."""
    assert t>=2 and 0<z<=D
    n=t-1
    a=lower_power(n-1,z)
    b=min(D,a+n-1)
    p=a*(D-z)//D
    P=min(D,p+n)
    return p,P,(D-P)*D//z,up((D-p)*D,z),a,b


def totals(t,z):
    """Tail and prefix bounds plus the lower pair total, all scaled by D."""
    if t<2:return (0,0,0,0,0)
    n=t-1
    p,P,s,S,_,_=endpoint(t,z)
    return (D-up((D+n*z)*P,D),D-(D+n*z)*p//D,
            t*D-2*S+(n-1)*p,t*D-2*s+(n-1)*P,s-n*P)


@lru_cache(120000)
def corrections(t,lo,hi):
    """Directed offsets to subtract from lower and add to upper totals."""
    if t<2:return (0,0,0,0,0)
    n=t-1
    delta=hi-lo
    p,P,s,S,a,A=endpoint(t,lo)
    q,Q,r,R,b,B=endpoint(t,hi)
    a,A,b,B=n*a,n*A,n*b,n*B
    dp,dP=p-Q,P-q
    ds,dS=s-R,S-r
    # Clear all denominators before taking the five positive ceilings.
    U=delta*A-D*dp
    V=max(0,D*dp-delta*B)
    R=delta*(dS-a)+D*dP
    S=max(0,delta*(ds+b)-D*dP)
    return (up(max(0,n*delta*dP*D-(D+n*lo)*V),4*D*D),
            up(max(0,(D+n*hi)*U-n*delta*dp*D),4*D*D),
            up(max(0,(n-1)*U*hi-2*S*D),4*D*hi),
            up(max(0,2*R*D-(n-1)*V*lo),4*D*lo),
            up(max(0,R*D-n*V*lo),4*D*lo))


@lru_cache(350000)
def stats(i,z,with_total=False):
    """Lower and upper bounds on h_i, and a lower bound on d_i, in units 1/D."""
    if i<2 or not z:
        return (0,0,0,0) if with_total else (0,0,0)
    lo,hi=power_bounds(i-1,z)
    v=D+(i-1)*z
    excess=D-up(2*D*D-lo*(2*D+(i-2)*z),i*z)
    result=max(0,D-up(hi*v,D)),D-lo*v//D,max(0,excess)
    if not with_total:return result
    total_hi=min(i*D,i*D-(2*D*D-hi*(2*D+(i-2)*z))//z)
    return (*result,total_hi)

GRID=1024
STEP=D//GRID
assert GRID*STEP==D

@lru_cache(None)
def debit_table(L):
    var=up(D*D,4*L)
    values=[]
    for i in range(GRID+1):
        x=i*STEP
        d=(isqrt(x*x+var)+2-x)//2
        assert 0<=d<2**44 and 16*L*d*(x+d)>=D*D
        assert not values or values[-1]>=d
        values.append(d)
    return tuple(values)

def prev_upper(t,z):
    """h_(t-1) uses the same lower power as the endpoint for t."""
    if t<3:return 0
    return D-endpoint(t,z)[4]*(D+(t-2)*z)//D


def slope(table,i,j):
    """A downward-rounded slope anchored at i, in units of 1/U."""
    assert 0<=i<=j<=GRID
    return min(U,U*(table[i]-table[j])//((j-i)*STEP)) if i<j else 0


@lru_cache(None)
def late_slopes(L):
    table=debit_table(L)
    return tuple(slope(table,0,j) for j in range(GRID+1))


def reprice(c,b,terms,k,m,debit,zero,dual_a=0,*,pair_weight=None):
    """One division per price before substituting the signed lower bounds."""
    cash=0
    coeff=U**2*dual_a
    trials=[]
    for t,w,A,beta,C,fee in terms:
        assert c<b and (t==c or t>=b)
        assert min(w,A,beta,C)>=0
        R,V,J=w*A//t,w*beta//t,w*C//t
        cash+=w*fee-J*debit
        if t>=b:
            coeff+=J*((t-c)*U-(U if pair_weight is None else pair_weight))
            cash+=J*(t-c)*zero
        trials.append((t,R,V,J))
    return U*cash+(coeff*k*D)//m,trials


def collect_prices(c,b,cash,trials,early,late,*,pair_weight=None):
    """Collect all clipping terms into the four shared columns and D(t)."""
    s,e=early
    assert 0<=s<=U and len(late)==len(trials)
    pay=sum(J for _,_,_,J in trials)
    base=cash-pay*c*e
    H=pay*c*s
    B=0
    dc=-pay*s
    db=0
    weighted=[]
    for (t,R,V,J),r in zip(trials,late,strict=True):
        assert 0<=r<=U and (r==0 or t>b)
        if t==c:
            dc+=U*J
        elif pair_weight is not None:
            H+=J*pair_weight
            B+=J*(t-b)*r
            dc+=U*J
            db-=J*r
        else:
            db+=J*(U-r)
            B+=J*((b-c-1)*U+(t-b)*r)
        weighted.append((t,U*R,U*V+J*r))
    return base,H,B,dc,db,weighted


def block_test(c,b,terms,prices,k,m,n,L,record=None):
    """Certify one crossing by affine bounds at a shared frequency."""
    table=debit_table(L)
    slopes=late_slopes(L)
    zero=-table[0]
    debit=isqrt(up(D*D,L))+1
    assert L*debit*debit>=D*D
    p,y,h,l=prices
    cash,trials=reprice(c,b,terms,k,m,debit,zero,l-y-h)
    pairs=[]
    def index(x):
        assert x<=D
        return up(max(0,x),STEP)
    def good(lo,hi):
        early=(0,U*table[0])
        if lo and trials:
            i=max(0,totals(c,lo)[0]-prev_upper(c,hi))//STEP
            j=index(totals(c,hi)[1])
            s=slope(table,i,j)
            early=(s,U*table[i]+s*i*STEP)
            if record is not None:pairs.append((i,j))
        late=[]
        for t,_,_,_ in trials:
            if lo and t>b:
                j=index(prev_upper(t,hi)-totals(b,lo)[0])
                late.append(slopes[j])
                if record is not None:pairs.append((0,j))
            else:
                late.append(0)
        base,wc,wb,mc,mb,weighted=collect_prices(c,b,cash,trials,early,late)
        weights=[p*U*U,y*U*U,wc+h*U*U,wb+l*U*U,abs(mc),mb]
        for _,R,V in weighted:
            weights.extend((R,V))
        def inputs(z):
            if not lo:
                assert mc>=0
                return [m*D*D//(n*hi)-D,0,0,-totals(b,hi)[1],0,0]+[0]*(2*len(weighted))
            H=totals(c,z)[0]-corrections(c,lo,hi)[0]
            B=totals(b,z)[1]+corrections(b,lo,hi)[1]
            db=totals(b,z)[2]-corrections(b,lo,hi)[2]
            dc=(totals(c,z)[2]-corrections(c,lo,hi)[2] if mc>=0
                else -totals(c,z)[3]-corrections(c,lo,hi)[3])
            values=[4*m*D*D*(lo+hi-z)//(n*(lo+hi)**2)-D,z,H,-B,dc,db]
            for t,_,_ in weighted:
                values.extend((totals(t,z)[4]-corrections(t,lo,hi)[4],
                               totals(t,z)[2]-corrections(t,lo,hi)[2]))
            return values
        left=inputs(lo)
        right=inputs(hi) if lo else left
        if any(base+sum(w*x for w,x in zip(weights,row,strict=True))<=0 for row in (left,right)):
            return False
        if record is not None:
            record(L,lo,hi,pairs,c,b,terms,(base,weights,left,right))
        return True
    first_limit=D//max(1,max((t for t,*_ in terms),default=c))
    def cover(lo,hi):
        pairs.clear()
        if hi<=(2*lo if lo else first_limit) and good(lo,hi):
            return 1
        assert hi>lo+1,(c,b,lo)
        mid=(lo+hi)//2
        return cover(lo,mid)+cover(mid,hi)
    return cover(0,D)

def check(row,cases,refine=False,n=n,*,blocks=False,record=None,block_checker=block_test,first=1):
    assert not blocks or refine
    if refine:
        g,k,L,rows=row
        err=1
    else:
        g,k,L,err,rows=row
    assert 0<k<n-g and g>0 and L>=1 and err>0
    m=k+g
    if refine:
        cap=49+int(L*log(n*k,m*m)//U)
        assert cap>=48
    else:
        cap=1+int(L*log(n*(m+k),m*m)//U)
        assert (n*(m+k))**L < 2**cap*(m*m)**L
    assert (n*(N*k+m))**L*N < 2**cap*(N*m*m)**L
    assert N>m and (refine or 16*L*err**2*m>=10**8*(m+8*k))
    def noise(i):
        if not refine:
            return 4*(err*(D//10000))**2
        v=up(D**2*(m+8*k),4*m*L)
        if i>=3:
            v=min(v,up(D**2*(i+12),4*i*L))
        return v
    F=log(2**64,2*k)
    P=-log(k,2**64)
    theta=(log(2**64,k)-15*U)//49
    assert 0<theta<U and len(cases)<=(48 if refine else 32)
    @lru_cache(None)
    def trial(t,f):
        q=min(Q(9,10),Q(19*t*m,100*n))
        r=min(Q(3,4),Q(f,t))
        assert 0<q<1 and 0<r<1 and 3<=t<=20000
        a,b=r.numerator,r.denominator
        z=b**t-(b-a)**(t-1)*(b+(t-1)*a)
        A=F+log(q.numerator*a*a*(b-a)**(t-2),(q.denominator-q.numerator)*z)
        beta=chord(k,g,-log(b-a,a),theta,cases,refine)
        C=P+log(a,b-a)-beta
        assert A>0 and C>0 and A+C+3*beta<=160*U
        rounds=7*(t-1) if blocks else 8*t
        fee=n*log(q.denominator-q.numerator,q.denominator)-P*(t-1)*k-rounds*U-280*U
        fee-=up(160*U*m*comb(t,2),N)
        return A,beta,C,fee*D//(t*m)

    def verify(c,b,mix,p,y,h,l):
        assert min(p,y,h,l)>=0 and c>0
        assert b>c or (not mix and b==l==0)
        terms=[]
        times={0}
        for t,f,w in mix:
            assert w>0 and (t<=c or t>=b)
            terms.append((t,w,*trial(t,f)))
            times.add(t)
        if blocks:return block_checker(c,b,terms,(p,y,h,l),k,m,n,L,record)
        i=0
        while i<max(times):
            times.add(i)
            i+=max(1,i//(30 if refine else 12))
        grid=sorted(times)
        ranges= [(i,j,noise(i)) for i,j in zip(grid,grid[1:])]
        def cover(lo,hi):
            H=stats(c,lo)[0]
            B,db=stats(b,hi)[1],stats(b,lo)[2]
            score=(p*(m*D*D//(n*hi)-D)+y*(lo-up(k*D,m))
                   +h*(H-up(k*D,m))+l*(k*D//m-B))*U
            # Sum the lower bound on the signed clipping correction.
            gains={}
            s=0
            for i,j,var in ranges:
                diff=H-stats(j,hi)[1] if j<=c else stats(i,lo)[0]-B if i>=b else 0
                s+=(j-i)*((diff-isqrt(diff*diff+var)-1)//2 if refine or diff>0
                          else -err*(D//10000))
                if j in times:
                    gains[j]=s
            for t,w,A,beta,C,fee in terms:
                hit,_,d=stats(t,lo)
                x=t*d if t<=c else b*db+(t-c-1)*k*D//m-(b-c-1)*B
                gain=gains[t]
                x=(x+gain)//t
                score+=w*(A*hit*D//(hi*t)+C*x+beta*d+fee)
            if score>0:return 1
            assert hi>lo+1,(g,c,b,lo,score)
            mid=(lo+hi)//2
            return cover(lo,mid)+cover(mid,hi)
        return cover(0,D)
    assert first == 1 or (blocks and first == 2)
    prev=first
    cells=0
    for r in rows:
        cells+=verify(prev,*r)
        prev=r[0]
    assert prev==0
    trials=trial.cache_info().currsize
    print(g,k,cap,trials,cells,flush=True)
    return cap,trials

@lru_cache(None)
def chain():
    from radius_closure import auxiliaries
    cases=auxiliaries().copy()
    total=286
    for row in json.loads(Path(__file__).with_suffix(".json").read_text()):
        cap,count=check(row,cases)
        cases.append((*row[:2],cap))
        total+=count
    assert total==1033 and cases[-1]==(42484,24838,5600)
    stats.cache_clear()
    return tuple(cases)


@lru_cache(None)
def refined_chain():
    cases=list(chain()[:-1])
    total=0
    for row in json.loads(Path(__file__).with_name("radius_ladder.json").read_text()):
        cap,count=check(row,cases,True)
        cases.append((*row[:2],cap))
        total+=count
    stats.cache_clear()
    assert len(cases)==45 and total==1628
    return tuple(cases)


def lifted_credit(W,r):
    """Price for the 67,322-mark trial, with rate r in billionths."""
    theta=(log(2**64,W)-15*U)//49
    assert 0<theta<U and 0<r<10**9
    return chord(24838,42484,-log(10**9-r,r),theta,chain()[:-1])


if __name__=='__main__':
    for W in (1683,4000,8000):
        print(W,[lifted_credit(W,r*10000)*10000//U for r in (969,1500,2000,3000)])

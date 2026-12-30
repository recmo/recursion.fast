"""Directed inequality checks for RadiusProjection.md. Keep assertions enabled."""
from functools import lru_cache
from math import comb
from pathlib import Path
import numpy as np
import json
from radius_blend import log,up,U
from radius_lift import chain,chord
from radius_moments import minorants
k,m,n,N=24838,67322,12582912,2**23
D=10**14
S=10**8
target=[(955,135),(3500,30),(4900,35),(28000,800)]
T=1300
quads=minorants(k,m,116).tolist()
assert N>m and 1000*log(m*m,n*(m+k))+77*116*U>0
assert 1000*log(m*m,n*k)+54*116*U>0


@lru_cache(40)
def table(z):
    zero=D
    lower=[];upper=[];first=[];v=[];v1=[]
    for i in range(1,T+1):
        p0=zero
        zero=p0*(D-z)//D
        p1=i*z*p0//D
        top=D-zero-p1
        lower.append(max(0,top-i-1-i*i))
        upper.append(top)
        first.append(D-zero)
        v1.append(min(D,p0+i-1))
        v.append(0 if i==1 else min(D,prior+i-2))
        prior=p0
    return lower,upper,first,v,v1


@lru_cache(256)
def bonus(t,z):
    # Lower bound at the left endpoint, truncating only after evaluation there.
    s=0
    if not z:return 0
    p=D
    for bit in bin(t-29)[2:]:
        p=p*p//D
        if bit=='1':
            p=p*(D-z)//D
    num=p*z**29
    den=D**29
    for j in range(29,2,-1):
        s+=comb(t,j)*num//den*log(comb(j,2))
        num=num//z*(D-z)
    return s


def fraction(cut,l):
    if not cut:return S
    return min(S,max(0,2*l*S//(cut*10**8)-S//2))


def entropy(x):
    return sum(u*log(S,u) for u in (x,S-x) if u)//S


def scale(ar,x,y):
    # Independent random site types add at most 1/(4m) to the variance.
    extra=up(1000*S,4*m*116) if x<S and y>0 else 0
    return [(u*x//S,(v*y+S-1)//S,(e*y+S-1)//S+extra) for u,v,e in ar]


def coeffs(cut,ids,first,weight,price,t,smooth):
    c0=0;bs=[];hs=[]
    centers=[]
    for i,idx in enumerate(ids,1):
        assert 0<=idx<len(quads)
        c,b,h=quads[idx]
        center=0
        for z,w in target:
            prob=fraction(cut,z*10**8) if smooth else S*int(z>=cut)
            center+=w*table(z*10**8)[2 if first else 1][i-1]*prob//S
        center//=1000
        # The center lies within 10^-7 of the true target mean.
        assert 0<=center<=D and i*i+i+1+D//S+5<=D//10**7
        centers.append(center//(D//S))
        weights.append(up(weight*m*price*h*S,10**9*(t-1)*k*U*100000))
        c0+=c*10+h*(center**2)*S//(D*D*100000)
        bs.append(b*1000-up(2*h*center*1000,D))
        hs.append(116*h)
    coords.append((cut,first,np.array(centers,dtype=np.int64)))
    return c0,np.array(bs,dtype=np.int64),np.array(hs,dtype=np.int64)


def prepare(term,cases,smooth=False):
    wt,(cut,t,W,q,j,f,r),ib,ia=term
    assert 0<=cut<=10**6 and 30<=t<=T and len(ib)==len(ia)==t-1
    assert 0<q<S-j<S and 0<f<S and 0<r<S and 2<=W<2**64-k and wt>0
    F=log(2**64,k+W)
    P=-log(W,2**64)
    theta=(log(2**64,W)-15*U)//49
    assert 0<theta<U
    beta=chord(k,m-k,-log(S-r,r),theta,cases)
    cb=F+log(r,S-r)-beta
    ca=P-F
    cf,cr=log(S-f,S),log(S-r,S)
    a0=F+log(q,S-j-q)+2*log(f,S)
    a1=F+log(j,(S-j-q)*comb(t,2))
    assert min(a0,a1,cb,ca,beta)>0 and cf<0 and cr<0
    assert max(a0,(cr-cf)*t,a1+2*U)+beta+ca+cb<= (159 if smooth else 160)*U
    fixed=n*log(S-j-q,S)-P*(t-1)*k-8*U*t-up(160*U*m*comb(t,2),N)-280*U
    parts=[coeffs(cut,ib,False,wt,cb,t,smooth),coeffs(cut,ia,True,wt,ca,t,smooth)]
    def score(l,h,arrays):
        low,high=table(l),table(h)
        hot=l>=cut*10**8
        x=y=S if hot else 0
        if smooth:
            x=fraction(cut,l)
            y=min(S,fraction(cut,h)+1)
            hot=y>0
            arrays=scale(arrays,x,y)
        hit=low[0][t-1]
        if hot:
            lo=sum(low[0][:t-1]);hi=sum(high[1][:t-1])
            gap=(t-2)*high[1][t-1]-lo
            v=a0*hit+cr*hi+cf*gap
            price=v//(h if v>=0 else l)+beta*lo//D if l else min(cf,cr)*t*comb(t,2)*h//D
        else:
            price=(a1*hit+bonus(t,l))//h
        if smooth and x<S:
            pair=(a1*hit+bonus(t,l))//h
            price=pair+min(x*(price-pair),y*(price-pair))//S
            price+=min(entropy(x),entropy(y))*hit//h
        def bound(z,b,g,first):
            if not hot:return z
            u,v,e=arrays[first]
            sl=slice(0,t-1)
            return z+int(((b*np.where(b>=0,u[sl],v[sl])-g*e[sl])//S).sum())
        B,A=(bound(*row,i) for i,row in enumerate(parts))
        return wt*(m*(price*S+cb*B+ca*A)+fixed*S)//((t-1)*k*U)
    return score


def arrays(l,h):
    low=table(l);high=table(h)
    out=[]
    for j in [0,1]:
        a=np.array(low[2 if j else 0],dtype=np.int64)
        if j:a-=np.arange(1,T+1)
        b=np.array(high[2 if j else 1],dtype=np.int64)
        a=np.maximum(0,a)//(D//S)
        b=(b+D//S-1)//(D//S)
        q=np.array(low[3+j],dtype=np.int64)
        q=(q+D//S-1)//(D//S)
        e=(b*up(S*h,D)+S-1)//S
        e=(e*q+S-1)//S
        if j==0:
            factor=S+np.arange(T)*up(S*h,D)
            assert np.all(e<=((2**63-1-S)//factor))
            e=(e*factor+S-1)//S
        assert np.all(e<=10*S) and np.all(a<=b)
        out.append((a,b,e))
    return out
weights=[]
coords=[]
pivots=[912,6999,3299,3999,7000,5499,1000000]


def coordinates(l,ar,h=None):
    lo=[];hi=[]
    for cut,first,c in coords:
        if h is not None:
            u,v,_=scale(ar,fraction(cut,l),min(S,fraction(cut,h)+1))[first]
            lo.append(u[:len(c)]-c-1)
            hi.append(v[:len(c)]-c)
        elif l>=cut*10**8:
            u,v,_=ar[first]
            lo.append(u[:len(c)]-c-1)
            hi.append(v[:len(c)]-c)
        else:
            lo.append(-c-1)
            hi.append(-c)
    return np.concatenate(lo),np.concatenate(hi)


smooth_pivots=[923,4634,11235,999999,55053,3770]
mix=np.array([[1970,-235,2686,-1708,-65,-3672],
              [2338,-199,-3059,574,22,-2061],
              [-1013,-50,-124,76,3,-734]],dtype=np.int64)


def projection(smooth=False):
    # Trial coordinates in units S. Basis in units 10^4.
    basis=[]
    for z in (smooth_pivots if smooth else pivots):
        l=z*10**8
        lo,hi=coordinates(l,arrays(l,l),l if smooth else None)
        basis.append((lo+hi+10000)//20000)
    B=np.stack(basis)
    if smooth:
        B=(mix@B+5000)//10000
    g=np.array(weights,dtype=np.int64)
    assert sum(weights)<=100*S and min(weights)>=0 and np.abs(B).max()<=10001
    if smooth:assert sum(weights)==8193828795
    else:assert sum(weights)==8013425475
    if not smooth:assert sum(weights)*(440001**2)*1000 < 156*S*10**14
    # Floating regression only proposes integer coefficients.
    op=np.linalg.solve((B*g)@B.T,B*g)
    def bound(l,ar,h=None):
        lo,hi=coordinates(l,ar,h)
        a=np.rint(op@(lo+hi)/2).astype(np.int64)
        assert np.all(lo<=hi)
        assert np.all((a>=-10**7)&(a<=10**7))
        fit=a@B
        r=(np.maximum(abs(lo-fit),abs(hi-fit))+9999)//10000
        assert np.max(r)<=30000
        return int(g@(r*r))
    return bound


def check_profiles():
    # Bound the distance for every splitting inside each interval.
    def check(rows,exception):
        assert sum(w for w,_,_ in rows)==1000
        lo=hi=0
        for w,l,h in rows:
            assert 0<=l<=h<=D and w>=0
            u,v=coordinates(l,arrays(l,h),h)
            lo=lo+w*u
            hi=hi+w*v
        radius=np.maximum(-lo,hi)+exception*S
        # The coordinate numerators have denominator 1000*S.
        square=sum(g*int(r)**2 for g,r in zip(weights,radius))
        assert square*1000 < 155*S*(1000*S)**2
    for d,exc in [(160,1),(140,7),(100,18)]:
        check([(w,y*(1000-d)*10**5,y*(1000+d)*10**5) for y,w in target],exc)
    for cold,l,h,exc in [(3000,26000,31000,1),(2500,25500,31500,2),(3400,27000,29000,2)]:
        for w in [790,820]:
            check([(1000-w,0,cold*10**8),(w,l*10**8,h*10**8)],exc)


def main(data,smooth=False):
    (p,y),terms=data
    assert min(p,y)>=0
    cases=chain()[:-1]
    assert len(cases)==23 and len(terms)==(5 if smooth else 9)
    weights.clear()
    coords.clear()
    fn=[prepare(term,cases,smooth) for term in terms]
    residual=projection(smooth)
    if smooth:check_profiles()
    def cover(l,h):
        # Compare with a constant and with the residual plus 0.1.
        v=p*(m*S*D//(n*h)-S)+y*(S*l//D-up(k*S,m))
        if h>2*l and h>D//1000:
            z=(l+h)//2
            return cover(l,z)+cover(z,h)
        ar=arrays(l,h)
        v+=sum(f(l,h,ar) for f in fn)
        if smooth:
            if v>155*10**14 and v>10*(residual(l,ar,h)+10**15):return 1
        elif v>156*10**14 and v>10*(residual(l,ar)+10**15):return 1
        assert l+1<h,(l,v)
        z=(l+h)//2
        return cover(l,z)+cover(z,h)
    points=sorted({0,D}|{t[1][0]*10**8 for t in terms})
    print(sum(cover(l,h) for l,h in zip(points,points[1:])),len(fn))

if __name__=="__main__":
    import sys
    smooth=sys.argv[1:]==["--smooth"]
    path=Path(__file__).with_name("radius_smooth.json" if smooth else "radius_projection.json")
    main(json.loads(path.read_text()),smooth)

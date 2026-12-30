"""Directed check for clipping at two predecessor counts. See RadiusBridge.md."""
from functools import lru_cache
from math import comb
import numpy as np
from radius_blend import log, up, U
from radius_lift import refined_chain, chord
from radius_moments import minorants
from radius_secant import improve

n,k,m,t = 12582912,24838,63000,384
S = 10**15
D = 10**6
b = 157*S//1000
hot,cold = 13000,1100
width = 1

@lru_cache(None)
def coefficients():
    table = minorants(k,m,100).tolist()
    vals = np.zeros(10000,dtype=np.int64)
    improve(vals,157,1000,10,10**10)
    # Majorize E(D-b)_+ by c + .039 x + 2.5 x^2 at conditional mean x.
    c = max((i+1)*10**6-int(v)-39000*i-250*i*i for i,v in enumerate(vals))
    return table,c*(S//10**10)


def tails(y):
    # Directed probabilities at each predecessor count.
    lo,hi = y-width,y+width
    left,right = [S],[S]
    for _ in range(t):
        left.append(up(left[-1]*(D-lo),D))
        right.append(right[-1]*(D-hi)//D)
    one,two,pair = [None],[None],[None]
    for i in range(1,t):
        one.append((S-left[i],S-right[i]))
        two.append((max(0,S-left[i]-up(i*lo*left[i-1],D)),
                    S-right[i]-i*hi*right[i-1]//D))
        pair.append(i*lo*right[i-1]//D)
    return one,two,pair


def prices(cases):
    W=8192
    P=51*U
    F=log(1<<64,k+W)
    theta=(P-15*U)//49
    R=log(6,994)
    beta=chord(k,m-k,-log(994,6),theta,cases,True,0)
    # Fixed pair prior fitted around .876 mass on the hotter interval.
    q=[0]+[max(1,m*(876*hot*(D-hot)**(i-1)+124*cold*(D-cold)**(i-1))
                 *S//(1000*n*D**i)) for i in range(1,t)]
    e=S-sum(i*v for i,v in enumerate(q))
    assert 0<e<S
    price=[0]+[F+log(q[i],e)+(t-i-1)*log(994,1000) for i in range(1,t)]
    cb,ca=F+R-beta,P-F
    assert min(price[1:])>0 and min(cb,ca,beta)>0
    assert max(price)+cb+ca+beta<160*U
    assert 2**34*(n*(hot+width+70000))**10 < 2**77*(m*D)**10
    fee=n*log(e,S)-P*(t-1)*k+t*log(1,n*t+1)-(8*t+280)*U
    fee-=up(160*U*m*comb(t,2),2**34)
    return fee,price,cb,ca,beta


H,C=tails(hot),tails(cold)

def profile(w,v,kind):
    def mix(h,c):
        return (w*h+v*c)//D
    def upper(h,c):
        return -mix(-h,-c)
    def variance(z,y,i,j):
        l,h=z[i]
        if j==0:
            v=h*(S-l)
        else:
            l2,h2=z[abs(j)]
            v=(3*h+h2)*S-(l+l2)**2 if j>0 else (h2-l)*(S-l2+h)
        return up(v*(y+width),10*S*(D-y-width))
    def var(i,j=0):
        return upper(variance(H[kind],hot,i,j),variance(C[kind],cold,i,j))
    low=[0]+[mix(H[kind][i][0],C[kind][i][0]) for i in range(1,t)]
    high=[0]+[upper(H[kind][i][1],C[kind][i][1]) for i in range(1,t)]
    table,c0=coefficients()
    rows=[]
    for i in range(1,t):
        sq=up(high[i]**2,S)+var(i)
        rows.append([k*low[i]//m]+[(c*S+100*(d*low[i]-h*sq))//10**7 for c,d,h in table])
    def pair(i,j):
        L=low[i]+low[j]
        T=high[i]+high[j]
        moment=up(9*T*T,10*S)+up(3*high[i]+high[j],10)-4*k*L//m+up(4*k*k*S,m*m)
        moment+=up(9*var(i,j),10)
        d=high[j]-low[i]
        loss=c0+up(39*d,1000)+up(5*(up(d*d,S)+var(i,-j)),2)
        return (L+2*k*S//m-b-up(moment*S,4*b)-loss)//2
    return rows,pair,low


def evaluate(ends,cost):
    fee,price,cb,ca,beta=cost
    totals=[S*fee]*len(ends)
    gains=[0]*len(ends)
    for kind,rate in enumerate([ca,cb]):
        data=[profile(w,v,kind) for w,v in ends]
        rows=[el[0] for el in data]
        indices=[max(range(len(group[0])),key=lambda l:sum(y[l] for y in group)) for group in zip(*rows)]
        starts,dist=((36,6),(102,10))[kind]
        for x,(r,pair,low) in enumerate(data):
            base=[0]+[v[j] for v,j in zip(r,indices)]
            bonus=sum(pair(i,i+dist)-base[i]-base[i+dist] for i in range(starts,starts+dist))
            gains[x]+=m*rate*bonus
            totals[x]+=m*rate*sum(base)
            if kind:
                w,v=ends[x]
                totals[x]+=m*sum(beta*low[i]+price[i]*((w*H[2][i]+v*C[2][i])//D)
                                 for i in range(1,t))
    return [(v//(S*U),(v+g)//(S*U)) for v,g in zip(totals,gains)]


def vertices(w):
    # Round the kink at 8,384,000 / 9 to the left.
    v = 0 if w>=931555 else (8384000-9*w)//4
    assert 0<=v<=D-w and w+v>=930000
    return [(w,D-w),(w,v)]


def check(cases):
    assert (1<<77)*m**10>n**10
    cost=prices(cases)
    assert coefficients()[1]<=120032000000
    edges=[876800,877600,880000,890000,900000,910000,920000,930000,931555,960000,D]
    for lo,hi in zip(edges,edges[1:]):
        assert lo<hi
        result=evaluate(vertices(lo)+vertices(hi),cost)
        print(lo,hi,min(x for x,_ in result),min(y for _,y in result),flush=True)
        assert min(y for _,y in result)>9000
        if lo==edges[0]:
            assert result[0][0]<-11000 and result[0][1]>9000


if __name__=="__main__":
    check(refined_chain())

"""Directed auxiliary radius checks for RadiusClosure.md."""
import json
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path
from radius_crossing import stats, D, lg, n

data = json.loads(Path(__file__).with_suffix('.json').read_text())
N = 2**48


def check(g,k,bonus,error,rows):
    m = g+k
    p,a,beta,e = Q(m,n),Q(k,m),Q(bonus,1000),Q(error,10000)
    cap = 1+max(int(-440*lg(p/(1+a))),48+int(-440*lg(p/(a+Q(1,N)))))
    assert (1+a)**440 < 2**cap*p**440
    assert (a+Q(1,N))**440*N < 2**cap*p**440
    assert N>m and 4*440*e**2 >= Q(1,4)+2*a
    assert lg(Q(comb(m,k))) >= beta*(m-k)
    P = -lg(Q(k,2**64))
    F = lg(Q(2**64,2*k))

    @lru_cache(None)
    def trial(t):
        q = min(Q('.9'),Q('.19')*t*p)
        r = min(Q('.75'),Q(3,t))
        A = F+lg(q/(1-q))+2*lg(r)+(t-2)*lg(1-r)
        C = P+lg(r/(1-r))-beta
        assert 0<A<64 and 0<C<66 and beta<2 and 3<=t<=20000
        base = lg(1-q)/(t*p)-P*a*(t-1)/t-Q(280,t*m)-Q(132*comb(t,2),N)
        return A,C,base

    def prove(c,b,mix,P0,Y,H,L):
        assert min(P0,Y,H,L)>=0 and all(t>=b and w>0 for t,w in mix)
        assert bool(mix)==bool(b) and (b>c or b==L==0)
        def cover(l,h):
            v = P0*(p*D/h-1)+Y*(Q(l,D)-a)+H*(stats(c,l)[2]-a)
            if b:
                # h_b upper by the complementary probability at the right.
                upper = hit_upper(b,h)
                v += L*(a-upper)
                num = b*stats(b,l)[0]-(b-c-1)*(upper-a)
                for t,w in mix:
                    A,C,base = trial(t)
                    dt,_,ht = stats(t,l)
                    X = (num+(t-b)*a)/t-e
                    v += w*(base+A*ht*D/(t*h)+C*X+beta*dt)
            assert isinstance(v,Q)
            if v>0:
                return 1
            assert h-l>1,(g,b,l,float(v))
            mid = (l+h)//2
            return cover(l,mid)+cover(mid,h)
        return cover(0,D)

    prev = 1
    cells = 0
    for row in rows:
        assert prev>0
        cells += prove(prev,*row)
        prev = row[0]
    assert prev==0
    count = trial.cache_info().currsize
    print(g,k,cap,count,cells,flush=True)
    stats.cache_clear()
    return cap,count


@lru_cache(None)
def hit_upper(t,z):
    x = D
    for bit in bin(t-1)[2:]:
        x = x*x//D
        if bit=='1':
            x = x*(D-z)//D
    return 1-Q(x*(D+(t-1)*z),D*D)


if __name__ == '__main__':
    print(sum(check(*case)[1] for case in data))

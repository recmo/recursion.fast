"""Directed integer checks for RadiusFlats.md, with assertions enabled."""
from math import comb
from pathlib import Path
import json

from radius_blend import D, U, log, up

V = 10**14
S = 10**80
CASES = [
    (14155776,21734,48902,77,24),
    (4980736,1362,3065,77,22),
    (2490368,101,228,76,11),
    (13893632,21734,47815,77,24),
    (5373952,1362,3269,77,23),
    (2752512,101,253,76,12),
]
bonus = [0,0]+[log(i+1,i-1) for i in range(2,12)]


def gain(t,price,y,j):
    # Upper bounds on the masses from zero to j.
    z = V-y
    mass = S
    for bit in bin(t)[2:]:
        mass = up(mass*mass,S)
        if bit=='1':
            mass = up(mass*z,V)
    tail = S-mass
    score = 0
    for i in range(1,min(j+1,t)):
        mass = up(mass*(t+1-i)*y,i*z)
        tail = max(0,tail-mass)
        if not tail:
            break
        score += tail*(price if i==1 else bonus[i])
    return score


def check(case,rows):
    n,k,m,cap,rank = case
    assert k<m<n and len(rows)==rank-1
    prev = up(n-k+1,m-k+1)
    count = 0
    worst = V
    for r,(M,j,offset,common,terms) in enumerate(rows,2):
        assert prev<M<=1<<cap and 1<=j<=11 and min(offset,common)>=0
        count += len(terms)
        prices = []
        cost = offset*n+common*(k-r)
        credit = common
        F = log(1<<64,k)
        P = -log(k,1<<64)+U
        for t,q,w in terms:
            assert r<t<=M and 0<q<D and w>0
            price = F-U+log(q,(D-q)*comb(t,2))
            assert price>0
            fee = P*r*(k+t-1-r) + (t+280)*U - log(1,k) - n*log(D-q,D)
            credit += w*(P*r+log(1,n))//U
            cost += up(w*fee,U)
            prices.append((t,price,w))
        # Use the same small safety factor on all the dual weights.
        assert 1001*credit>=1000*V
        margin = m*V-up(n*j*V,M+1)-up(cost*1001,1000)
        assert margin>0, (n,r,margin)
        worst = min(worst,margin//m)
        limit = up(prev*V,M+1)
        left = 0
        while left<limit:
            value = offset+sum(w*gain(t,price,left,j)//(U*S)
                               for t,price,w in prices)
            right = value*1001//1000
            assert right>left,(n,r,left,right)
            left = right
        prev = M
    print(n,k,m,rank,prev,count,worst*10**6//V,flush=True)
    return count


def sample(case, rows, params):
    from fractions import Fraction
    n,k,m,cap,R = case
    t,a,b = params
    bounds = [1,up(n-k+1,m-k+1)]+[row[0] for row in rows]
    high = Fraction(101*m,100*n)
    size = 1<<cap
    assert a<=R+2 and (b==t or b<=R+2)
    global_bad = sum(Fraction(comb(t,i)*bounds[i-2],size)
                     for i in range(2,a+1))
    local_bad = n*sum(comb(t,i)*high**(i-1)*min(high,Fraction(bounds[i-2],size))
                      for i in range(2,min(R+2,b)+1))
    if b==t:
        local_bad += n*comb(t,R+3)*high**(R+3)
    bad = global_bad+local_bad
    assert bad < 1
    print(t,a,b,'ppb',up(bad.numerator*10**9,bad.denominator),
          'debit',up(2*n*bad.numerator,bad.denominator))


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_suffix('.json').read_text())
    total = sum(check(*item) for item in zip(CASES,data,strict=True))
    assert total < 512
    print("trials",total)
    params = [(934,6,934),(5242,5,5242),(34730,3,9),
              (962,6,962),(4936,5,4936),(31220,3,9)]
    for item in zip(CASES,data,params,strict=True):
        sample(*item)

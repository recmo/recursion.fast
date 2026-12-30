"""Directed checks for the sequential rank argument in RadiusStages.md."""
from fractions import Fraction
from math import comb, isqrt

from radius_blend import U, log, up
from radius_trim import S, hits

n, k, m = 12582912, 24838, 66930
t = 1250
K = (t-1)*k
N = 1 << 23
eta = 115
assert -1000*log(m*m,n*k) < 54*eta*U
table = [(10,200000),(20,110000),(30,49000),(40,22000),(50,12000),
         (60,7000),(75,4300),(95,3000),(t,2200)]
outside = 1600
assert all(2 <= w < (1<<64)-k for _,w in table+[(0,outside)])
odds = log(16,984)
base = log(131,413) + t*log(984,1000) + 2*odds


def reward(w):
    return log(1<<64,k+w)


def cost(w):
    return -log(w,1<<64)


pair = reward(outside)+log(456,413*comb(t,2))
assert 0 < pair and pair-log(1,comb(t,2)) < 60*U


def check_pair_curve():
    # Bound g(y) below by 11449 times a piecewise linear function.
    ratios = [log(c+1,c-1) for c in range(2,18)]
    D = 10**6
    for j in range(650,1600):
        miss = up(S*(D-j)**t,D**t)
        mass = up(miss*t*j,D-j)
        tail = max(0,S-miss-mass)
        value = pair*tail
        for c,ratio in enumerate(ratios,2):
            mass = up(mass*(t+1-c)*j,c*(D-j))
            tail = max(0,tail-mass)
            value += ratio*tail
        right = j+1
        assert value*D >= 11449*U*S*(right-max(0,1300-right))


def clipped(h,x,y):
    # First or second hit probability lies in [x/S,y/S].
    if h <= k:
        return h*x
    sq = max((h*x-k*S)**2,(h*y-k*S)**2)+8100*h*y*(S-x)
    return max(k*x,(h*x+k*S-isqrt(sq)-1)//2)


def check(p,H,L):
    assert 0 < L < k < H < m
    assert 0 < p <= 340
    assert 10000*(1000+eta*m) <= 8100*1000*(10000-p)
    beta = log(comb(H,k))//(H-k)
    assert 0 < beta < 3*U
    early,_ = hits(Fraction(p,10000),t)
    late,_ = hits(Fraction(340,10000),t)
    # Summation by parts on the slot of the second hit.
    e = base+reward(table[-1][1])-2*beta
    assert 0 < e < 4*U and base+reward(table[0][1])-2*beta >= -U
    gain = e*early[-1][0]
    for (end,w),(next_end,v) in zip(table,table[1:]):
        assert end < next_end and w > v
        gain -= (reward(v)-reward(w))*late[end][1]
    credit = gain*10000//(340*S)
    assert 0 <= credit <= 90*U
    # Slot-specific coefficients for each clipped count.
    terms = []
    a = b = S
    for i,(x,y) in enumerate(early[:-1],1):
        a,b = a*(10000-p)//10000,up(b*(10000-p),10000)
        w = next(w for end,w in table if i<=end)
        v = cost(w)+odds-beta
        u = cost(outside)-cost(w)
        assert v > 0 and u >= 0 and u+v < 52*U
        terms.extend([(v,x,y),(u,S-b,S-a)])

    def total(h):
        return sum(c*clipped(h,x,y) for c,x,y in terms)//S

    # Below k the lower bound is linear. Above k check intervals
    # using the lower endpoint's marks and upper endpoint's cost.
    loss = 11449*U-credit-beta*t*(S-b)//S
    assert 0 < loss and loss+beta*t <= 11451*U
    assert total(1) > loss and total(1)+1-loss <= 50000*U
    best = total(L)-loss*L
    right = H
    while right > k:
        left = max(k,right-max(10,(H-right)//3))
        best = min(best,total(left)-loss*right)
        right = left
    bits = (best + 11449*U*m + n*log(413,1000)
            - K*cost(outside) + t*log(1,n*t+1))//U
    bits -= up(160*m*comb(t,2),N)
    print(p,H,L,bits,'budget',(bits-280)//11451)
    return bits


if __name__ == '__main__':
    check_pair_curve()
    for p,H,L,budget in [
        (310,51600,21000,123), (305,51600,21000,62),
        (300,51500,21000,84), (280,51000,21000,226),
        (250,50000,21000,551), (200,48000,22000,965),
    ]:
        assert check(p,H,L) >= 280+11451*budget

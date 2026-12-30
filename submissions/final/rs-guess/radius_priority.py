"""Directed two-class mask scores. See RadiusPriority.md."""
from fractions import Fraction
from math import comb, isqrt

from radius_blend import U, log, up
from radius_trim import S, hits

n, k, m = 12582912, 24838, 66930
t, W = 1075, 100000
K = (t-1)*k
F = log(1 << 64, k+W)
G = -log(W, k+W)
# Site probabilities .104, .480, .416. High mask rate 1/50.
R = log(1,49)
high = F + log(104,416) + 2*R + t*log(49,50)
low = F + log(480,416*comb(t,2))
assert low > 0
slope = 10678


def pair_debit(cap):
    # For 0 <= y <= cap/10^6, pair gain >= slope*y - debit.
    # Work in units S for probability, U for bits.
    debit = 0
    base = 10**6
    ratios = [log(c+1,c-1) for c in range(2,18)]
    for j in range(cap):
        # Upper-rounded masses for 0 and 1, then through 17.
        miss = up(S*(base-j)**t,base**t)
        mass = up(miss*t*j,base-j)
        tail = max(0,S-miss-mass)
        value = low*tail
        for c,ratio in enumerate(ratios,2):
            mass = up(mass*(t+1-c)*j,c*(base-j))
            tail = max(0,tail-mass)
            value += ratio*tail
        debit = max(debit,up(slope*U*(j+1),base)-value//S)
    return debit


def clipped(h,bounds):
    total = 0
    for lo,hi in bounds[:-1]:
        # u in [lo/S,hi/S]. The extra 1 in k covers self-overlap.
        sq = max((h*lo-k*S)**2,(h*hi-k*S)**2) + k*h*hi*(S-lo)
        total += max(k*lo,(h*lo+k*S-isqrt(sq)-1)//2)
    return total//S


def check(rate,H,L,debit):
    p = Fraction(rate,1000)
    assert m*p.denominator < (1 << 53)*p.numerator
    beta = log(comb(H,k))//(H-k)
    cb = F+R-beta
    ch = high-2*beta
    assert 0 < cb < 50*U and -debit <= ch <= 0
    assert 0 < beta < 4*U and low-log(1,comb(t,2)) < 60*U
    hit = S-up(S*(p.denominator-p.numerator)**(t-1),p.denominator**(t-1))
    assert beta*t < slope*U
    bounds,_ = hits(p,t)
    late = sum(lo for lo,_ in bounds[:-1])

    # The per-label bound increases up to k. From k through H
    # use monotonicity of the clipped count in the number of sites.
    assert 0 < cb*late+beta*t*hit-slope*U*S <= 33000*U*S
    assert 0 < L <= k < H < m
    best = cb*L*late//S + beta*t*L*hit//S + slope*U*(m-L)
    for h in range(k,H,50):
        right = min(h+50,H)
        score = (cb*clipped(h,bounds) + beta*t*right*hit//S
                 + slope*U*(m-right))
        best = min(best,score)
    # Above H the chord loses at most beta*t per extra mark.
    assert slope*U*S+beta*t*(S-hit) <= 10679*U*S
    margin = (best + n*(log(416,1000)-debit)
              - (F+G)*K + log(1,K+1))//U
    assert 100*t*m*comb(t,2) < 1 << 53
    print(rate,H,L,'margin',margin)
    return margin


if __name__ == '__main__':
    d = pair_debit(1900)
    for rate,H,L,budget in [
        (20,44000,22500,416),
        (25,46000,20000,310),
        (30,47000,20000,473),
        (35,45000,20000,2872),
        (35,47000,20000,1182),
        (35,48000,20000,330),
        (35,48200,20000,158),
        (40,48500,20000,426),
        (50,49500,20000,289),
        (70,50500,20000,238),
    ]:
        assert check(rate,H,L,d) >= 282+10679*budget

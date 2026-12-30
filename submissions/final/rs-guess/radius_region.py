"""Directed check of the conditional list bounds in RadiusRegion.md."""
from math import comb

from radius_blend import D, S, U, log, site, up


def check(n,k,m,h,C,t,z,a,b):
    # C and z in tenths, the two nonnegative multipliers in thousandths.
    w = m-k
    assert 0 < h <= k < m <= n and min(a,b) >= 0
    K = m+t*(k-h)
    F = log(1 << 64,2*k)
    pair = F+log(z,10*comb(t,2))
    assert 0 < pair and pair-log(1,comb(t,2)) < 64*U
    assert t <= 1 << 23
    fee = (n*log(10,10+z)+m*log(100*m,272*n)-t*m*U
           -(F+U)*K+log(1,K+1))
    # Uniform lower bound on adjusted expected score, scaled by S*U.
    left = 0
    best = None
    while left < D:
        right = min(D,left+max(1,left//256))
        H,_,_,bonus = site(left,t)
        gain = w*D*(H*pair+bonus)//right
        gain += a*U*S*(w*D-n*right)//(1000*right)
        gain += b*n*U*S*(10*n*left-C*w*D)//(10000*w*D)
        best = gain if best is None else min(best,gain)
        left = right
    score = (best+fee*S)//(U*S)-up(64*w*comb(t,2),1<<23)
    print(m,h,C,t,score,flush=True)
    assert score > 281


if __name__ == '__main__':
    for n,k,m,trials in [
        (14155776,21734,48902,[
            (18473,11,931,12,6316,5764),
            (19560,20,694,4,3738,2040),
            (20647,40,570,4,1932,773)]),
        (4980736,1362,3065,[
            (1175,11,6363,20,6143,8299),
            (1225,20,3532,4,3577,1607),
            (1293,40,2903,4,1923,631)]),
        (2490368,101,228,[
            (90,11,38679,12,5771,6346),
            (95,20,28819,4,3348,2201),
            (98,40,21473,4,1778,703)]),
    ]:
        for args in trials:
            check(n,k,m,*args)

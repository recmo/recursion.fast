"""Directed integer score for RadiusHermite.md."""
from math import comb, isqrt

from radius_blend import D, S, U, log, site, up


def check(n, k, m, t, q, r, tolerance, rho, gamma, *, paired=False):
    # q, r in units of 1/D. Tolerance and R in ppm, gamma in per mille.
    K = (t-1)*k
    assert k % 2 == 0 and K+1 <= 2**40
    assert 0 < q < D and 0 < r < D and 0 < gamma < 1000
    F = 64*U+log(1, 3*k)
    G = -log(2, 3)
    beta = 178*U//100
    assert log(comb(m,k)) >= beta*(m-k)
    R = log(r, D-r)
    z = site(r,t)[1]
    cs = F+2*R+log(q*S,(D-q)*z)+t*log(D-r,D)-2*beta
    cb = F+R-beta
    assert min(cs,cb) > 0
    extra = 0
    if paired:
        half = k//2
        beta2 = 95*U//100
        assert log(comb(m,half)) >= beta2*(m-half)
        # Compare with the coefficient used in the ordinary score.
        gain = -R*half-beta*(m-k)
        assert gain > 0
        rate = beta2+gain//(m-half)
    # Probability bounds on empty sites for low and high frequencies.
    lo, hi, den = m*(10**6-tolerance), m*(10**6+tolerance), n*10**6
    assert 0 < lo <= hi < den
    low_empty = high_empty = S
    base = bonus = flags = 0

    def loss(x, limit, scale):
        # x and limit are normalized by m. Return in units of 1/S.
        variance = up(scale**2*rho, 4*10**6)
        gap = x-limit
        return up(gap+isqrt(gap**2+variance)+1, 2)

    cap = k*S//m
    for i in range(t+1):
        u = max(0, S-up(low_empty*(den-lo+i*lo),den-lo))
        v = high_empty*i*lo//(den-hi)
        upper = S-high_empty*(den-hi+i*hi)//(den-hi)
        single = up(low_empty*i*hi,den-lo)
        if i == t:
            break
        if i == t-1:
            live = S-low_empty
        base += max(0, u-loss(u,cap,S))
        if upper < cap:
            lam = min(S,cap*S//max(1,upper)-S)
            penalty = loss(up((S+lam)*upper,S),cap,S+lam)
            bonus += max(0, gamma*lam*u//(1000*S)-penalty)
            flags += upper
        elif paired:
            extra += rate*max(0,m*gamma*u//1000-half*S)
        if 2*upper < cap:
            mu = min(S,(cap//2-upper)*S//max(1,single))
            penalty = loss(upper+up(mu*single,S),cap//2,S)
            bonus += max(0, gamma*mu*v//(1000*S)-penalty)
            flags += single
        low_empty = up(low_empty*(den-lo),den)
        high_empty = high_empty*(den-hi)//den
    score = (cs*n*u + cb*m*base + beta*t*m*live
             + m*(F*bonus-U*flags)
             + S*(n*log(D-q,D)-(F+G)*K-40*U))
    if paired:
        score += extra-t*S*U
        assert 128*t*m*comb(t,2) < 2**77
        assert score > 281*S*U
        return score//(S*U)
    assert 128*t*m*comb(t,2) < 2**77
    # First two hits already witness a nonzero location derivative.
    assert n*comb(t,2) < 2**77
    columns = n*u*(1000-gamma)*1000//(S*(10**6+tolerance))
    assert columns >= {(48902,10000):4412367, (48902,1000):4923153,
                       (3065,10):558665}[m,tolerance]
    print(m,t,tolerance,rho,gamma,score//(S*U),columns)
    assert score > 281*S*U


if __name__ == '__main__':
    check(14155776,21734,48902,850,79000000,372000,10000,1000,600)
    check(14155776,21734,48902,850,79000000,372000,1000,1000,560)
    check(4980736,1362,3065,4150,72400000,73100,10,340,845)

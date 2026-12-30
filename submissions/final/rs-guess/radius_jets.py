"""Directed bounds for the common jets in RadiusJets.md."""
from math import comb, isqrt

Q = 1 << 60


def ceil_ratio(a, b):
    return -(-a // b)


def check(n, k, m, h, t, rho, permille):
    d = ceil_ratio(k, h)
    K = (t-1)*d
    # F, A in hundredths. W = 2d, J = n/m.
    F = max(i for i in range(6401) if (3*d)**100 << i <= 1 << 6400)
    A = min(i for i in range(6401) if n**100 <= m**100 << i)
    assert 3**100 < 2**59 * 2**100 and F > 2*A
    assert (K+1) <= 2**40
    # y in [0.99p,1.01p].
    den = 100*n*n
    lo, hi = 99*m*n, 101*m*n
    assert 0 < lo < hi < den
    empty_hi = empty_lo = Q
    B = 0
    for i in range(t+1):
        u = max(0, Q-ceil_ratio(empty_hi*(den-lo+i*lo), den-lo))
        if i == t:
            break
        if i == t-1:
            other = Q-empty_lo
        variance = ceil_ratio(m*m*Q*Q*rho, 4000)
        B += max(0, (m*u+d*Q-isqrt((m*u-d*Q)**2+variance)-1)//2)
        empty_hi = ceil_ratio(empty_hi*(den-lo), den)
        empty_lo = empty_lo*(den-hi)//den
    score = ((F-2*A)*n*u + (F-A)*B - ((F+59)*K+145*t*m+4000)*Q)
    score -= ceil_ratio((F-A)*t*m*other*permille, 1000)
    assert score > 272*100*Q
    assert 64*t*m*comb(t, 2) < 2**76
    print(n, h, t, permille, score//(100*Q))


if __name__ == '__main__':
    for n,k,m,rho,trials in [
        (14155776,21734,48902,1,[(609,100),(420,190),(317,235)]),
        (4980736,1362,3065,1,[(3555,74),(2440,163),(1827,213)]),
        (2490368,101,228,6,[(25530,39),(17811,130),(13573,180)]),
    ]:
        for h,(t,loss) in zip((2,4,8),trials):
            check(n,k,m,h,t,rho,loss)

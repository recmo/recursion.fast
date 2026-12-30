"""Directed proof checks for RadiusQuotient.md."""
from math import comb, isqrt

from radius_blend import S, up
from radius_hermite import check


def rank(n, k, m, tol, rho, gamma, sizes):
    lo, hi, den = m*(10**6-tol), m*(10**6+tol), n*10**6
    low_empty = high_empty = S
    cap = up(k*S,m)
    variance = up(S*S*rho,4*10**6)
    result = 0
    for i in range(max(sizes)):
        u = max(0, S-up(low_empty*(den-lo+i*lo),den-lo))
        v = high_empty*i*lo//(den-hi)
        lam = min(S,max(0,S+(u-cap)*S//max(v,1)))
        gap = cap-u-(S-lam)*v//S
        cost = up(gap+isqrt(gap**2+variance)+1,2)
        result += m*(lam*v*(1000-gamma)//(1000*S)-cost)
        if i+1 in sizes:
            assert n*comb(i+1,2) < 2**77
            print('size',i+1,'quotient rank >=',result//S)
            assert result//S >= sizes[i+1]
        low_empty = up(low_empty*(den-lo),den)
        high_empty = high_empty*(den-hi)//den


if __name__ == '__main__':
    for n,k,m,t,q,r,tol,rho,gamma,sizes in [
        (14155776,21734,48902,850,79000000,372000,10000,1000,565,
         {850:1266923,2317:2459244}),
        (14155776,21734,48902,850,79000000,372000,1000,1000,530,
         {850:1667343,2317:3017638}),
        (4980736,1362,3065,4150,72400000,73100,10,340,790,
         {6501:58670,13001:150387}),
    ]:
        score = check(n,k,m,t,q,r,tol,rho,gamma,paired=True)
        print('marks',m,'gamma below',gamma,'per mille, score',score)
        rank(n,k,m,tol,rho,gamma,sizes)

    # Compare with a sufficient cutoff from the full-mask union bound.
    from radius_jacobian import verify
    verify(14155776,21734,48902,850,63,0,3*21734)
    verify(4980736,1362,3065,6501,98,0,3*1362)

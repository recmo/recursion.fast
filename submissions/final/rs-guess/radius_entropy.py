"""Directed bounds for RadiusEntropy.md. eta, h and delta in thousandths, beta in hundredths."""
from fractions import Fraction as Q
from math import comb, isqrt

from radius_trim import hits, up, S
from radius_jacobian import upper_log, S as L


def verify(n, k, m, t, W, J, beta, eta, h, delta, C, D):
    assert 0 < k < m and 0 < h < 1000 and 0 < eta < 1000
    assert 1000*delta < eta*h*45
    assert comb(m, k)**100 >= 1 << (beta*(m-k))
    assert 0 < beta <= 200 and 0 < W < 2**64-k and J >= 1
    F = 64*L-upper_log(W+k)
    G, A = upper_log(W+k, W), upper_log(J)
    cs = 100*(F-2*A)-2*beta*L
    cb = 100*(F-A)-beta*L
    assert cs > 0 and cb > 0 and C > 0 and D > 0
    p = Q(m, n)
    # Q_i in units of (m*S)^2, with a ceiling on the variance term.
    def rate(y):
        return eta*10**6 + up(10**12*y.numerator, (1000-h)*y.denominator)

    def square(x, r):
        return ((m*x-k*S)**2 +
                up(m*m*(r*x*(S-x)+h*250000*S*S), 10**9))

    ds = [isqrt(square((x+y)//2, rate(p))) for x,y in hits(p,t)[0][:-1]]
    assert min(ds) > 0

    def endpoint(y):
        return y, hits(y,t)[0], (S*pow(y.denominator-y.numerator,t-1))//pow(y.denominator,t-1)

    def bound(left, right):
        lo, low, miss = left
        hi, high, _ = right
        r = rate(hi)
        total = 0
        for (x,_),(_,y),d in zip(low,high,ds):
            def tangent(v):
                return (m*v+k*S)//2-up(d,4)-up(square(v,r),4*d)
            # For rate > 1 replace x(1-x) by its upper bound 1/4
            # in the excess, so the remaining quadratic is concave.
            if r > 10**9:
                def tangent(v):
                    extra = up(m*m*(r-10**9)*S*S,4*10**9)
                    return (m*v+k*S)//2-up(d,4)-up(square(v,10**9)+extra,4*d)
            total += min(tangent(x),tangent(y))
        multi = low[-1][0]*hi.denominator//hi.numerator
        gain = (cs*multi+cb*total//m+beta*L*t*(S-miss))//(100*t)
        if not lo:
            return gain + (D*63-6*C)*L*S
        ratio = lo/p
        loglo = -upper_log(ratio.denominator,ratio.numerator)
        # log(hi/lo) >= (1-lo/hi)/ln(2) in base two.
        adj = min(D*(p/lo-1), D*(p/hi-1)+C*Q(1442,1000)*(1-lo/hi))
        return gain + C*S*loglo + (S*L*adj)//1

    # At y < p/64 bound rewards over the entire interval. The dual
    # adjustment increases with p/y there (log base two).
    assert D*64 > 2*C
    left = endpoint(p/64)
    minimum = bound(endpoint(Q(0)),left)
    while left[0] < 1:
        x = left[0]/p
        step = 512 if Q(3,4) <= x <= Q(4,3) else 128 if Q(1,2) <= x <= 2 else 32
        # Round the next endpoint up to a multiple of p/65536.
        z = x*(step+1)/step
        right = endpoint(min(Q(1),p*up(z.numerator*65536,z.denominator)/65536))
        minimum = min(minimum, bound(left,right))
        left = right

    K = (t-1)*k
    margin = (minimum*t*m//S - up(C*delta*t*m*L,1000)
              - (F+G)*K - upper_log(K+1))
    # Use the alternating Taylor bound for the small normalizer instead.
    assert 2*sum(Q(1,j*3**j) for j in (1,3,5,7)) > Q(1000,1443)
    fee = Q(1443,1000)*(Q(1,J)-Q(1,2*J**2)+Q(1,3*J**3))
    assert 2*sum(Q(1,j*3**j) for j in (1,3,5,7)) + Q(1,78000) < Q(1000,1442)
    bits = margin//L-up(n*t*fee.numerator,fee.denominator)
    bits -= up(132*m*comb(t,2),2**30)
    print(m,delta,'net bits',bits,flush=True)
    assert bits >= 264


if __name__ == '__main__':
    verify(15204352,24838,78859,580,44351,254,131,40,35,55,14,20)
    verify(3801088,1556,4622,2584,3027,1067,138,19,11,8,16,23)

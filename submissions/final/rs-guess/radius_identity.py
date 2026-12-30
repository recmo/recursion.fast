"""Directed integer bounds for RadiusIdentity.md."""
from math import comb, isqrt

from radius_blend import U, log, up

S = 10**32
STEPS = 2048


def power_upper(num, den, exponent):
    assert 0 <= num <= den
    value = S
    for bit in bin(exponent)[2:]:
        value = up(value*value, S)
        if bit == '1':
            value = up(value*num, den)
    return value


def check(n, k, m, t, percent, target):
    assert 4 <= t and k < m < n and percent > 0
    K = (t-1)*k
    W = 17*k//10
    bits = 76 if k == 101 else 77
    assert 2 <= W < 2**64-k and comb(t, 2)*(64*n+bits*t+4) < 2**bits
    # Empty-mask probability at the uniform law, rounded up.
    miss = power_upper(n-m, n, t-1)
    empty = up(miss*(n+(t-1)*m), n)
    assert 0 < empty < S
    # Each multiplication rounds by < 1 unit with at most t-1 leaves.
    assert S > 4*t*t
    norm = S+4*t*t
    F = 64*U+log(1, W+k)
    a = F+log(S, empty)+t*log(n-m, n)
    b = log(m, n-m)+bits*U//(m-k+1)
    fee = (n*log(empty, norm)+K*log(W, W+k)+log(1, K+1)
           -281*U+bits*U*t-up(bits*U*t*m, m-k+1))
    assert F > 0 and a+2*b > 0
    # Lower bound for each endpoint of the multiplier interval.
    def endpoint(lam):
        A = a+2*b
        B = (t-1)*a+t*b-(t-2)*lam
        debit = 0
        if B > A:
            # At the stationary point, B*y-A = (B-A)/(t-2).
            den = (t-2)*B
            peak = power_upper(den-B-(t-3)*A, den, t-3)
            debit = up(t*(t-1)*(B-A)*peak*percent*m*m, 200*(t-2)*n*S)
        cs, ch = a-2*lam, b+lam
        # The lower and upper endpoints bracket the uniform expectations.
        s = n*(S-empty if cs >= 0 else S-empty+4*t*t)
        h = t*m*(S-miss if ch >= 0 else S-miss+2*t)
        return fee-lam*K-debit+(cs*s+ch*h)//S

    prev, low = endpoint(0), 0
    best = None
    for i in range(1, STEPS+1):
        high = F*i//STEPS
        nxt = endpoint(high)
        # Bound sqrt(t*lam*(F-lam))*m/2 on the closed interval.
        j = min(2*high, max(2*low, F))
        penalty = up(m*(1+isqrt(t*j*(2*F-j))), 4)
        margin = (min(prev, nxt)-penalty)//F
        best = margin if best is None else min(best, margin)
        prev, low = nxt, high
    print(m, t, percent, best, 'required', target)
    assert best >= target > 0


if __name__ == '__main__':
    check(14155776, 21734, 48902, 932, 2, 2350000)
    check(4980736, 1362, 3065, 5185, 2, 410000)
    check(2490368, 101, 228, 34730, 2, 13000)
    check(13893632, 21734, 47815, 961, 2, 2180000)
    check(5373952, 1362, 3269, 4898, 2, 590000)
    check(2752512, 101, 253, 30900, 2, 155000)
    check(14155776, 21734, 48902, 776, 40, 610000)
    check(4980736, 1362, 3065, 4743, 20, 100000)
    check(2490368, 101, 228, 34540, 3, 4100)
    check(12582912, 24838, 66684, 398, 60, 1100000)
    check(6029312, 1556, 3924, 3675, 40, 140000)
    check(2490368, 101, 238, 30512, 10, 9000)

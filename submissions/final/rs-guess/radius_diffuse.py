"""Directed moment bounds for the diffuse incidence obstruction in RadiusDiffuse.md."""
from math import comb, isqrt

S = 1 << 96
CUT = 64
UNION = 110


def up(a, b):
    return -(-a // b)


def root32(a):
    """Round 2^(-96) a to its 32nd root, upwards in the same units."""
    for _ in range(5):
        a = isqrt(a*S) + 1
    return a

def moment(n, m, t, D, w, b, empty):
    # For 2 <= c <= 64 the best star uses every available label
    # if 2^w >= t. A smaller star cannot improve the bound.
    assert 1 << w >= t
    term = empty
    total = term
    choose = 1
    for c in range(1, min(CUT,t)+1):
        term = up(term*(t-c+1)*m, c*(n-m))
        choose = choose*(t-c+1)//c
        value = S
        if c >= 2:
            value = max(value, up((S << D)*c*(c-1), t*(t-1)),
                        up(S << (w*(c-1)), choose))
        total += up(term*root32(up(value, 1 << (b*c))), S)
    if t > CUT:
        # Dominate all terms beyond the cutoff by the geometric series
        # starting one step past it, using V_c <= 2^(w*c).
        assert D <= w*CUT and 0 <= w-b <= 16
        assert 4*t*m <= (CUT+1)*(n-m)
        total += term << (CUT//2)
    return total


def verify(n, k, m):
    D = 65-(k-1).bit_length()
    assert (k-1) << D >= 1 << 64
    assert (n+1)*(2**77+1)*2**9 <= 2**UNION
    assert (3*m*m)**k * 2**160 < (n*k)**k
    # Uniformity of site and two-site frequencies for the auxiliary family.
    assert 2**77*m**4 >= 10**8*n**4
    stop = up(12*n,m)
    w0 = (n//m).bit_length()-1
    assert (1 << w0)*m <= n
    assert (stop-1)*k*w0 >= (D-2*w0)*n+UNION*stop
    assert w0*k > UNION
    empty = S
    for t in range(1,stop):
        empty = up(empty*(n-m),n)
        if t < 2:
            continue
        if m == 2354:
            w,b = 29,17
        elif 10*t*m <= 27*n:
            w,b = 30,18
        elif 100*t*m <= 355*n:
            w,b = 25,13
        elif 10*t*m <= 46*n:
            w,b = 23,11
        else:
            w,b = 18,6
        M = moment(n,m,t,D,w,b,empty)
        # Compare M^(32n) to 2^(wK - btm - 32*UNION*t).
        exponent = w*(t-1)*k-b*t*m-32*UNION*t
        assert M > 0
        # Bound log2(M/S) by repeated squaring with upward rounding.
        a = M
        lg = 0
        for _ in range(42):
            shift = a.bit_length()-S.bit_length()
            a = up(a,1 << shift) if shift >= 0 else a << -shift
            lg = 2*lg+shift
            a = up(a*a,S)
        assert 32*n*(lg+1) <= exponent*2**41, (t,w,b)
    print(f'm={m}: checked 2..{stop-1}, analytic tail from {stop}')


if __name__ == '__main__':
    verify(15204352,24838,52605)
    verify(3801088,1556,2354)

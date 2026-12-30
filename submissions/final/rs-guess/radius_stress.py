"""Directed checks for RadiusStress.md and RadiusSlopes.md. Run with assertions enabled."""
from math import comb, isqrt
from fractions import Fraction

from radius_blend import D, S, U, log, power, up


def triple_bound(n,m,t,d,alpha):
    # For r=y/p bound Pr[Bin(t,y)>=3] below by
    # (alpha*r-35*(r-1)^2)/100 on each interval of width 1/L.
    L = 4096
    assert alpha <= 62 and 4*m<n
    for i in range(4*L):
        right = alpha*(i+1)*L-35*max(0,L-i-1,i-L)**2
        if right <= 0:
            continue
        x = D*i*m//(n*L)
        _, miss = power(x,t-2)
        tail = S*D*D-miss*((D-x)**2+t*x*(D-x)+comb(t,2)*x*x)
        assert tail*100*L*L >= right*S*D*D
    return n*(alpha*d/m-Fraction(35,50))/100


def check(n, k, m, t, target, *, slope=None):
    K = (t-1)*k
    assert t >= 100 and 64*n*comb(t,2) < 2**76
    p = m*D//n
    _, miss = power(p,t-1)
    # H(p) = 1 - (1-p)^(t-1) (1+(t-1)p).
    hits = S-up(miss*(n+(t-1)*m),n)
    # Lower bound on T at the uniform law.
    lo_miss, _ = power(p+1,t-1)
    excess = t*m*S-2*n*S+(2*n+(t-2)*m)*lo_miss
    assert excess >= K*S
    lower_s = n*hits-up(S*t*t*m*m,12*50*n)
    lo, _ = power(up(51*m*D,50*n),t-1)
    upper_h = t*m*(S-lo)
    # Empty-mask weight rounded up. Normalize with an upper bound.
    empty = S-hits
    norm = empty+S-((n+(t-1)*m)*lo_miss//n)
    assert norm >= S
    W = 2*k
    F = 64*U+log(1,W+k)
    a = F+log(S,empty)+t*log(n-m,n)
    b = log(m,n-m)
    assert a>0 and b<0 and lower_s>0
    fee = n*log(empty,norm)+K*log(W,W+k)+log(1,K+1)-281*U
    shortfall = up(m*(1+isqrt(t*S*S)),4)
    surplus = (a*lower_s+b*upper_h+fee*S)//(F*S)-up(shortfall,S)
    assert surplus >= target
    if slope is None:
        print(m,t,surplus,up(target,m-k))
        return
    M, cap, simple = slope
    d = Fraction((m-M+1)*((1 << (77-cap))-1), 1 << (77-cap))
    assert 0 < d < m and (m-d)*t >= 2*n
    for j,c in enumerate((490,160,39),2):
        assert comb(t,j)*1000 >= c*t**j
    assert (250-160)**2 < 4*(490-250)*39
    lower = n*d*d/(Fraction(51,50)*m*m-(m-d)**2)
    if k==21734:
        triples = triple_bound(n,m,t,d,60 if t==934 else 62)
        assert triples >= lower and 64*n*n*comb(t,2) < int(triples/2)*(1<<77)
        print(m,"simple triples",int(triples),int(triples/2),surplus-6*m)
    assert lower >= 2*simple
    assert 0 < F < 64*U and b < 0 and 0 <= a+b <= F
    assert 64*n*n*comb(t,2) < simple*(1 << 77)
    assert surplus-4*m >= target
    print(m,t,"mean simple sites >=",int(lower),
          "joint lower bounds",simple,surplus-4*m)


if __name__ == '__main__':
    check(14155776,21734,48902,934,2100000)
    check(4980736,1362,3065,5242,330000)
    check(13893632,21734,47815,962,1900000)
    check(5373952,1362,3269,4936,510000)
    check(2752512,101,253,31220,80000)

    check(14155776,21734,48902,934,1977878,slope=(42800,73,400000))
    check(13893632,21734,47815,962,1798295,slope=(42800,73,320000))
    check(5373952,1362,3269,4936,516315,slope=(3260,76,270))

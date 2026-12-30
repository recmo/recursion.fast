"""Directed moment calculation for RadiusPrefixLimit.md."""
from functools import lru_cache
from math import isqrt

P = 1 << 84
Q = 1 << 40
UNION = 116


def up(a,b):
    return -(-a//b)


def loghi(a,b):
    """Upper bound on Q log2(a/b) by upward squaring."""
    x = up(a*P,b)
    e = 0
    for _ in range(41):
        s = x.bit_length()-P.bit_length()
        x = up(x,1<<s) if s>=0 else x<<-s
        e = 2*e+s
        x = up(x*x,P)
    return e+1


@lru_cache(None)
def power(h,R):
    """Bracket P * 2^(h/R)."""
    target = (P**R << h) if h>=0 else P**R >> -h
    assert 84*R+h>=0
    lo,hi = 0,4*P
    assert hi**R > target
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**R<=target:
            lo=mid
        else:
            hi=mid
    return lo,hi


def raised(a,d):
    v=P
    while d:
        if d&1:
            v=up(v*a,P)
        d>>=1
        a=up(a*a,P)
    return v


def verify(n,k,m,D,u,R,extra):
    assert (k-1)<<D >= 1<<64 and D>2*u
    assert (4*isqrt(2*m)+6)<=2**11
    assert (3*m*m)**k * 2**160 < (n*k)**k
    assert 2**77*m**4 >= 10**8*n**4
    # Inverse probability of an exact row of weight m at rate 2^-u.
    C = (u*m+11)*Q + m*loghi(m,n) + (n-m)*loghi((n-m)<<u,n*((1<<u)-1))
    A,v = D-2*u,D-u
    stop = up(10*n,m)
    assert stop <= 1<<14
    assert (Q*(u*k-D*extra)-C)>UNION*Q
    assert Q*(A*n-u*(stop-1)*k+(UNION+D*extra)*stop)+C*stop < 0

    # Interval endpoints for Pr[Bin(j,p)=0] in units of P.
    empty=[(P,P)]
    for _ in range(stop):
        l,h=empty[-1]
        empty.append((l*(n-m)//n,up(h*(n-m),n)))

    def group(j,h):
        lo,hi=power(h,R)
        l,z=empty[j]
        onehi=up(z*j*m*hi,(n-m)*P)
        onelo=l*j*m*lo//((n-m)*P)
        total=raised(up((n-m)*P+m*hi,n),j)
        return z,onehi,total-l-onelo

    worst=None
    for t in range(2,stop):
        i=min(t,37*n//(25*m))
        if 10*t*m < 15*n:
            a,b=14,0
        elif 10*t*m < 24*n:
            a,b=14,-7
        elif 10*t*m < 42*n:
            a,b=17,-3
        else:
            a,b=19,-1
        z,o,r=group(i,a)
        Z,O,T=group(t-i,b)
        M=(z*(Z+O)*P+z*T*power(A,R)[1]
           +o*Z*power(-v,R)[1]+o*(O+T)*power(A-v,R)[1]
           +r*(Z+O+T)*power(A-2*v,R)[1])
        const=D*extra*t+(v-a)*i*m-v*(i-1)*k-u*(t-1)*k-b*(t-i)*m
        num=t*C+Q*(const+(R+1)*UNION*t)+R*n*loghi(M,P**3)
        assert num<0,(m,t,num)
        worst=max(worst or (num,t),(num,t))
    print(m,'tail',stop,'least spare bits in exponent',-worst[0]//((R+1)*Q),'at',worst[1])


if __name__=='__main__':
    verify(14155776,21734,48902,50,11,104,197)
    verify(4980736,1362,3065,54,14,28,11)
    verify(13893632,21734,47815,50,11,104,451)

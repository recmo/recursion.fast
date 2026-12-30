"""Search plain FFT round witnesses. Check them in Lean before use."""
from math import isqrt


def six(c,d,e,n):
    return (n+1)*(6*c*e+d*n*(2*n+1)-3*(c+d*e)*n)


def jl(n,a,r):
    assert a*a>n*r
    return n*(a-r)//(a*a-n*r)


def witness(n,d,a):
    # Use one common B and D per level if possible.
    for m in (512,256,1024,128,64):
        def surplus(D):
            M = min(D,(m*a-D-1)//d)
            return six(m*a-D,d,D+1,M)-n*six(m,1,D+1,min(m-1,M))
        l,r = m, m*a-2*d
        while r>l+3:
            u,v = (2*l+r)//3,(2*r+l)//3
            if surplus(u)<surplus(v):
                l=u
            else:
                r=v
        if max(map(surplus,range(l,r+1)))<=0:
            continue
        lo,hi = m,max(range(l,r+1),key=surplus)
        while lo<hi:
            mid=(lo+hi)//2
            if surplus(mid)>0:
                hi=mid
            else:
                lo=mid+1
        D=hi
        M=min(D,(m*a-D-1)//d)
        floor=isqrt(n*(d+1))+1
        for B in range(floor,a,max(1,(a-floor)//100)):
            left=60640-jl(n,B,d+1)-2*jl(n,a-1,d)
            if D**2*(a-B)**2+4*d*d*M*M*D**3*n*n<=left*2**128*(a-B)**2:
                return m,D,B


def screen(h,k,r):
    n,d=2**h,2**k-1+r
    for A in range(isqrt(n*(d+1))+r+1,n,25):
        if r==7 and jl(n,A-r,d)>708:
            continue
        if r==6 and jl(n,A-r,d)*33>60640:
            continue
        w=witness(n,d,A-r+1)
        if w:
            print(h,k,r,A,w,[(q,next(g for g in range(129) if
                2048*(A-1)**q*2**128<=1895*n**q*2**g)) for q in range(15,38)
                if 2048*(A-1)**q*2**128<=1895*n**q*2**24])
            return


if __name__=='__main__':
    screen(22,15,7)
    for h in range(18,23):
        screen(h,9,6)

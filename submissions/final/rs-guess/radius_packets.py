"""Directed bounds for RadiusPackets.md. Standard Python only."""
from math import comb, isqrt

Q = 1 << 64


def up(a, b):
    return -(-a//b)


def check(n, k, m, rho, t):
    # rho in thousandths. Site frequencies within 1% of m/n.
    lo, hi, den = 99*m, 101*m, 100*n
    assert 0 < lo < hi < den and n*comb(t,2) < 2**76
    cap = up(k*Q,m)
    empty = [Q]
    floor_empty = Q
    rank = k*Q
    lam = 0
    for i in range(t):
        u = max(0, Q-up(empty[i]*(den-lo+i*lo),den-lo))
        v = floor_empty*i*lo//(den-hi)
        # Any nondecreasing lambda and any mu in [0,1-lambda] work.
        seen = Q-empty[2*i//5]
        lam = max(lam, Q-up(cap*Q,max(1,seen)))
        w = Q-lam
        mu = max(0,min(w,(w*(u+v)-cap*Q)//max(1,v)))
        assert 0 <= lam <= lam+mu <= Q
        gap = cap-(w*u+(w-mu)*v)//Q
        variance = up(w*w*rho,4000)
        cost = up(gap+isqrt(gap*gap+variance)+1,2)
        reward = lam+2*den*mu//(2*den+(t-1-i)*hi)
        rank += m*(reward*v//Q-cost)
        empty.append(up(empty[i]*(den-lo),den))
        floor_empty = floor_empty*(den-hi)//den
    print(m,t,rank//Q)
    return rank//Q


def core(n, k, m):
    w = (m+2*k)//2
    t = n//(m-w+1)+1
    assert w>2*k and t*(m-w+1)>n
    print(m,'core',w,t,'fraction ppm',(w-2*k)*10**6//w)


if __name__ == '__main__':
    for n,k,m,rho,sizes in [
        (14155776,21734,48902,1,{850:3097325,1150:3423093}),
        (4980736,1362,3065,1,{4150:947185,6501:1200358}),
        (2490368,101,228,6,{30000:470181,45000:551053}),
    ]:
        core(n,k,m)
        for t in sizes:
            assert check(n,k,m,rho,t) >= sizes[t]

    # Full-mask sufficient cutoffs from RadiusDimension, with W=k.
    from radius_jacobian import S, upper_log
    for n,k,m,t,c in [
        (14155776,21734,48902,850,8609881),
        (4980736,1362,3065,4150,3036667),
        (2490368,101,228,30000,1857771),
    ]:
        K = (t-1)*k
        expense = t*m*upper_log(272*n,100*m)+upper_log(K+1)+K*S
        margin = c*(64*S-upper_log(2*k))-expense
        assert margin >= 280*S
        print(m,'cutoff',c,'margin',margin//S)

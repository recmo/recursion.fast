"""Finite rank windows for RadiusTangent.md. Integer bounds only."""
from radius_jacobian import upper_log, S


def miss_cost(total,h,count):
    # -ln(1-x) <= x/(1-x), 1/ln 2 < 1.443.
    return (1443*S*h*count+1000*(total-h)-1)//(1000*(total-h))


def verify(n,k,m,t,s_pct,one_pct,W):
    # Count masks by sending the support then a Bernoulli mask per site.
    s = (s_pct*n+99)//100
    one = (one_pct*n+99)//100
    h = t*m-one
    assert 0 < s < n and 0 < 2*h < s*t and s+one <= n
    assert 2 <= W < 2**64-k
    K = (t-1)*k
    # For larger support sizes the log cost grows more slowly than F.
    F = 64*S-upper_log(W+k)
    growth = upper_log(n-s,s)+miss_cost(s*t,h,t)
    assert growth < F
    mask = s*upper_log(n,s)+(n-s)*upper_log(n,n-s)
    mask += h*upper_log(s*t,h)+miss_cost(s*t,h,s*t-h)
    fee = K*upper_log(W+k,W)+upper_log(K+1)+upper_log(n+1)
    c = (mask+fee+270*S+F-1)//F
    free = s-c+1
    assert free>0
    slope = max(growth,0)
    # D >= s'-ceil(c+(s'-s)*slope/F)+1, for actual support s'.
    # The anchored zero row supplies m extra marks. The upper endpoint uses s' <= n-one.
    cmax = c+((n-one-s)*slope+F-1)//F
    low = (free+k-1)//k
    high = min(t-1,(n+cmax-1-m)//(m-k))
    assert 0 < low <= high
    print(m,t,s,one,c,free,low,high)


if __name__ == '__main__':
    verify(15204352,24838,52605,925,82,12,58955)
    verify(3801088,1556,2354,3213,58,26,4921)
    verify(3801088,1556,4622,2632,82,12,2496)
    verify(2752512,101,256,28000,72,18,161)
    verify(15204352,24838,78859,617,82,12,42204)

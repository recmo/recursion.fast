"""Finite dimension bounds for the incidence varieties in RadiusDimension.md."""
from fractions import Fraction as F
from math import ceil
from radius_jacobian import upper_log, S


def verify(n, k, m, t, pct, W):
    K = (t-1)*k
    c = ceil(F(n*pct, 100))
    assert 2*m <= n and 2 <= W < 2**64-k
    mask = t*m*upper_log(272*n, 100*m)
    components = c*upper_log(W+k) + K*upper_log(W+k, W)
    margin = (64*c*S-mask-components-upper_log(K+1))//S
    print(m, 'codimension', c, 'minimum free sites', n-c+1, 'margin', margin)
    assert margin >= 264


if __name__ == '__main__':
    verify(15204352,24838,52605,1003,72,56468)
    verify(3801088,1556,4622,1998,54,2356)
    verify(2752512,101,256,30536,77,147)

"""Directed checks for RadiusResidues.md. Use with assertions enabled."""
from fractions import Fraction as Q
from math import comb, isqrt

from radius_blend import D, S, U, log, power, up
from radius_hermite import check as hermite

n, k, m, t = 14155776, 21734, 48902, 934
p = Q(m, n)
K = (t-1)*k


def ceil(x):
    return -(-x.numerator // x.denominator)


def root(x):
    return Q(1+isqrt(x.numerator*S*S//x.denominator), S)


def hits(j, y):
    return 1-(1-y)**(j-1)*(1+(j-1)*y)


def check(ppm, corr, g, target):
    hermite(n,k,m,850,79000000,372000,ppm,corr,g,paired=True)
    low, high = (p*(1+sign*Q(ppm,10**6)) for sign in (-1,1))
    rho = Q(corr,10**6)
    assert rho >= Q(1,m) and 0 < low < high < 1
    # Conditional fluctuations of the average over other hit pairs.
    j = t-2
    prob = (1-low)**j
    width = 0
    for i in range(1,21):
        prob *= Q(j-i+1,i)*high/(1-low)
        width += prob*Q(4,(i+1)**2)
    width += comb(j,21)*high**21
    assert width < Q(36,100)
    noise = (t-1)*(high**2+rho*high)*width
    u = hits(t-1,high)
    region = u**2*(Q(1,m)+(rho-Q(1,m))*high/low**2)/2
    gap = u*Q(g,1000)-Q(k,m)
    lost = ceil(t*m*(gap+root(gap**2+noise+region))/2)

    # Count with the prior of RadiusStress, using the frequency interval.
    x = m*D//n
    _, top = power(x,t-1)
    bot,_ = power(x+1,t-1)
    empty = up(top*(n+(t-1)*m),n)
    norm = empty+S-bot*(n+(t-1)*m)//n
    W = 2*k
    F = 64*U+log(1,W+k)
    a = F+log(S,empty)+t*log(n-m,n)
    b = log(m,n-m)
    assert a>0>b and norm>=S
    fee = n*log(empty,norm)+K*log(W,W+k)+log(1,K+1)-281*U
    lower_s = n*hits(t,low)
    upper_h = t*m*(1-(1-high)**(t-1))
    assert t*m-2*n+(2*n+(t-2)*m)*(1-p)**(t-1) >= K
    variance = (rho+(u-hits(t-1,low))**2)/4
    shortfall = ceil(m*root(t*variance)/2)
    gross = (a*lower_s+b*upper_h+fee)//F-shortfall
    assert 64*n*comb(t,2) < 2**77

    # Charge all occupancies above nine at one dimension per extra hit.
    prob = (1-high)**t
    tail = t*high-9
    for i in range(9):
        tail += (9-i)*prob
        prob *= Q(t-i,i+1)*high/(1-high)
    debit = ceil(n*tail)
    gain = gross-lost-debit
    assert gain >= target > 0
    print(ppm,corr,g,gross,lost,debit,gain,up(gain,7),flush=True)
    # In RadiusFrame require 11.3 million occupied sites as well.
    delta1 = (1-low)**(t-1)-(1-high)**(t-1)
    delta2 = u-hits(t-1,low)
    var_sites = t*m*m*(rho+(delta1**2+delta2**2)/2)
    assert lower_s>11300000 and F>32*U
    cost = ceil(2*n*var_sites/(lower_s-11300000)**2)
    assert cost <= 42000
    print("joint",cost,gain-cost,up(gain-cost,7))


if __name__ == '__main__':
    check(1000,50,485,1598632)
    check(1000,100,490,973434)
    check(1000,150,495,435890)
    check(10000,70,520,713772)

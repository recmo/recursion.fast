# Derivative predictions from average coverage

Use the [L0 and L1 derivative test](RadiusSlope.md), with the same
domains, masks, list caps, rule libraries and exception. Use the
original marks throughout, including in the correlations. Set the
correlation to zero when either indicator is constant. Write

    S = Σⱼ Fₜ(yⱼ)/n,     R = Σⱼₗ yⱼₗ (ρⱼₗ)₊ / m²,

where Fᵢ(y) is the chance of at least two successes in i Bernoulli
trials of parameter y. S is the expected fraction of sites hit twice
or more. The following conditions suffice for the same derivative
failures. Individual sites may have zero frequency.

| Layer | Minimum S | Maximum R | Failures at least | Maximum R for simultaneous rank test |
|---|---:|---:|---:|---:|
| L0 | .905 | .0004 | 10,028 | .0002 |
| L1 | .857 | .0004 | 3,933 | .00036 |

For example, the mark distribution uniform on m-subsets omitting
⌊n/1000⌋ sites has R = 1/m and meets the coverage thresholds.
The pointwise lower frequency condition fails on the unused sites.

Only the averaging step changes. Keep the score Z of the derivative
test. We have E s/n = S. The other two estimates are

    E J/n ≤ .39t,
    E B/n ≥ pt(a−R/(16g)) − 2ap − (M(a−g)+M(a+g))/2,

where a = k/(2m), g = .03 and M is defined below.

## Time of the second hit

At a site of frequency 0 < y < 1 set x = ty/(1−y). Grouping by
the third success gives the expected contribution to J divided by t,

    Σ_{i=1}^{t−1} (i−1)i y²(1−y)^(i−1)/t
      = 2 Pr[Bin(t,y) ≥ 3]/x ≤ 2 H(x)/x,
    H(x) = 1−exp(−x)(1+x+x²/2).

For the inequality replace each bit by an independent count with
probabilities exp(−u) times 1, u, u²/2 for counts 0,1,2 and the
remaining mass at 3, where u = y/(1−y). This increases the chance
of a positive outcome since exp(u) ≥ 1+u. Adding two counts capped
at three adds their parameters by direct multiplication.

The derivative of H(x)/x has the sign of xH′(x)−H(x). This last
expression starts at zero, increases to x = 2 and decreases thereafter
to −1. It is positive at 3.36. At the maximum the ratio equals
x²/(2+2x+x²+x³), decreasing for x ≥ 3.36 and below .195 there.
The endpoints y = 0,1 contribute zero to J.

## One clipping bound for all slots

Condition on the next label. Then X = Lᵢ/m has mean μ equal to the
average of Fᵢ(yⱼ) over its marks. The conditional variance averages
at most R/4 by the [one-draw covariance bound](RadiusSlope.md#getting-the-sample-by-averaging).
With d = max(g,|μ−a|), apply 2|X−a| ≤ d+(X−a)²/d to obtain

    E[min(X,a) | label] ≥ (min(μ,a−g)+min(μ,a+g))/2
                           − Var(X | label)/(4g).

Concavity moves each minimum inside the average over the current
marks for a lower bound. On averaging labels, site j has weight
yⱼ/m. Thus after multiplying by p and summing over slots it suffices
to bound the following deficit for b = a±g,

    y Σ_{i<t} (b−Fᵢ(y))₊ ≤ 2by + M(b).

Put f(x) = 1−(1+x)exp(−x). For i ≥ 1 the binomial formula and
1−y ≤ exp(−y) give Fᵢ(y) ≥ f((i−1)y). Charge i = 0,1 at by each.
For the remaining terms use the concave function

    G(x) = 2−(1−b)x−(2+x)exp(−x),      G′(x) = b−f(x).

For i ≥ 2 with positive deficit, concavity gives

    y(b−Fᵢ(y)) ≤ y G′((i−1)y) ≤ G((i−1)y)−G((i−2)y).

Those indices form an initial segment starting at two. Telescope
from G(0) = 0 and use the maximum at z where (1+z)exp(−z) = 1−b.
Thus the remaining loss is at most

    M(b) = G(z) = 2−(1−b)(z+1+1/(1+z)).

The expression decreases in z, so lower
bounds on the two roots suffice. Use .95033 and 1.11368 on L0,
.86476 and 1.02830 on L1. Each needs one exponential comparison.
The discrete correction 2by is included even at sites of high
frequency. Summing it over sites and averaging thresholds gives 2ap.

## Simultaneous rank test

[The rational checks](radius_slope.py) yield E Z/n > .20 on both
layers. Since Z/n ≤ 64, more than 1/4096 of iid samples are distinct
and score above .18 n after subtracting binom(t,2)/2⁷⁷ for repeats.
This proves the derivative conclusion using the same weighted
experiment. No new probability budget is needed.

At the smaller R in the last column E Z/n > .38. To require
s ≥ .76 n as well, put Vⱼ = Fₜ(yⱼ)(1−Fₜ(yⱼ)) and
wⱼ = Vⱼ/√(yⱼ(1−yⱼ)), zero at deterministic sites. For positive
correlation, yⱼₗ ≥ ρⱼₗ √(yⱼ(1−yⱼ)yₗ(1−yₗ)). The one-draw
bound on covariance therefore gives

    Cov(Dⱼ,Dₗ) ≤ √(yⱼₗ (ρⱼₗ)₊ wⱼ wₗ),

where D indicates at least two hits. Sum and apply Cauchy–Schwarz
to get Var(s/n) ≤ p√R · Σⱼ wⱼ/n. Now Fₜ(y) ≤ ty/2 by counting
successes, and V/(1−y) ≤ 2/7. For y ≤ 1/8 use V ≤ 1/4, otherwise
use V ≤ 1−Fₜ(y) ≤ t(1−y)^(t−1). Hence w² ≤ t(1−Fₜ(y))/7 and

    Var(s/n) ≤ p √(Rt(1−S)/7).

Chebyshev bounds the probability of s < .76 n by .014. On that
event Z/n ≤ 13, so the qualifying probability before excluding
repeats exceeds (.38−13·.014−.18)/64. This leaves more than 1/4096
after excluding repeats, as required by the rank test.

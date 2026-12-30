# Counting a slope match at the second hit

This strengthens the ordinary slope test in [RadiusJets](RadiusJets.md).
It keeps the original polynomial dimension and charges one unknown
location for each second hit where we use Hermite interpolation.
Thus the score can use slope matches in a sample even when the most
common slope varies by site or there are many different slope classes.

Use the same independent binary-field draws from a set of size 2⁶⁴,
distinct locations on the marked support, and a list of more than 2⁷⁷
distinct polynomial tuples of degree below k. Each label has m marks
against the same table. Set p=m/n. For each site let y be its frequency,
and γ_j the probability that two independent uniform labels **among
those marking the site** have equal tuples of formal derivatives there.
Write γ for the mean of γ_j under site weights y/m. Take the average
positive correlation R of the mark indicators as in
[RadiusCovariance](RadiusCovariance.md).

Except with probability below 2⁻²⁷⁸ across the three tests, the following
strict inequalities hold for every such list with |y/p−1| ≤ δ at each
site and R at most the indicated bound.

| Layer | n | k | m | δ | Max R | γ below | Marks outside modal slope above |
|---|---:|---:|---:|---:|---:|---:|---:|
| L0 | 14,155,776 | 21,734 | 48,902 | .01 | .001 | .600 | 22.5% |
| L0 | 14,155,776 | 21,734 | 48,902 | .001 | .001 | .560 | 25.1% |
| L1 | 4,980,736 | 1,362 | 3,065 | .00001 | .00034 | .845 | 8.0% |

The modal slope mass at a site is at most the square root of the sum
of squared class frequencies there. Apply Jensen to get the last column.
The L1 row uses stronger hypotheses than the earlier slope test.

## Interpolation with newly introduced locations

Take an ordered sample of t distinct labels. Keep the first two hits at
each of the s sites with at least two hits. Discard singletons. At the
current label let a be the number of late hits (third or later) and b
the number of second hits. Keep A=min(a,k) arbitrary late hits as in
[RadiusTrim](RadiusTrim.md). Among the original late and second hits let
c and d respectively count those matching the slope of the first hit.
We will use two optional kinds of flags, enabled by the label index.

* If enabled, flag min(c,(k−a)₊) late hits matching the first slope.
  This is zero whenever trimming can remove any late hit.
* If enabled, flag min(d,(k/2−a)₊) second hits matching the first slope.
  Here k is even. Each such flag requires two interpolation slots.

If these numbers are C and E, then A+C+2E ≤ k. For a ≤ k/2 use
C ≤ a and for larger a use E=0. The flags impose linear equations
on coefficients at given locations. A scalar projection separating
the labels preserves all flagged equalities.

Subtract the first polynomial. In any irreducible family of solutions
with the required distinctness, reveal the coefficients in sample order.
All late locations are algebraic over earlier coefficients by the
nonzero polynomial difference at the first two hits. Reveal the E
flagged second locations now, costing at most E transcendental parameters.
At the A late locations the values are known, at C of them also the
first derivatives. At the E new locations both values and derivatives
are known. The difference of any two interpolants is divisible by
the product of the corresponding linear factors to powers one or two.
Thus there are A+C+2E independent scalar conditions even in
characteristic two. The net cost of this polynomial and the E
locations is at most k−A−C−E. After revealing each polynomial all
its second locations become algebraic. After the last polynomial
charge n−s free locations. The codimension is at least

    s+B+J−K,    B=sum A,    J=sum(C+E),    K=(t−1)k.

In particular a slope match can add a constraint before any third hit.
The first polynomial is fixed to zero and incurs no cost. The equations
with flags still obey the degree bound W+k after slicing in
[RadiusDimension](RadiusDimension.md), since the derivative equations
are linear in the coefficients with location degree at most k−2.

## Description and score

Use the trimmed prior of [RadiusBlend](RadiusBlend.md). Independently
per site it sends an empty mask with probability 1−q, otherwise a
Bernoulli(r) mask conditioned on at least two hits. Given the resulting
pattern, send one bit for each retained late hit and each second hit
whose corresponding kind of flag is enabled. The decoder knows the
kind of each retained hit because the first two are preserved. Call
the number of bits H. One compatible flag assignment suffices per
trimmed pattern. All trimmings have the same J and H.

Put W=2k, F=64−log₂(3k), G=log₂(3/2), β=1.78 rounded down on the
2⁻²⁴ grid and T=sum a. As in RadiusTrim there are at least
2^[β(T−B)] trimmings. Put Z=Pr[Bin(t,r)≥2] and L=log₂(r/(1−r)).
A lower bound for the log of the sum of weighted realization scores is

    c_s s + c_b B + β(T+2s) + F J − H
       + n log₂(1−q) − (F+G)K − 40,
    c_s = F + 2L + log₂(q/((1−q)Z)) + t log₂(1−r) − 2β,
    c_b = F + L − β.

Both coefficients are positive. This uses the fixed-pattern probability
bound of RadiusDimension, with K+1 ≤ 2⁴⁰. The random variable before
taking logs has expectation at most one. A distinct sample scoring
above 280 gives failure at most 2⁻²⁸⁰ by Markov.

## Expected bonuses

Sample independently with replacement. Let i count earlier labels.
For y in [l,h]=[(1−δ)p,(1+δ)p] write

    u ≤ Pr[Bin(i,y)≥2] ≤ U,    v ≤ Pr[Bin(i,y)=1] ≤ V.

Use endpoints for the first event and i l (1−h)^(i−1) and
i h (1−l)^(i−1) for the second, zero at i=0. With γ ≥ g we have
E c ≥ mgu and E d ≥ mgv. Indeed conditional on the current label
marking the site and the earlier hit indicators there, the current
label and first earlier hit are independent uniform marking labels.
This only concerns their distribution at that one site.

Put z=k/m. Enable late flags if U<z and second flags if U<z/2.
For any λ,μ in [0,1] the following hold for enabled flags.

    C ≥ λ c − ((1+λ)a−k)₊,
    E ≥ μ d − (a+μ b−k/2)₊.

These follow by clipping and c ≤ a, d ≤ b. To control overload,
condition on the current label. Each of a/m and (a+μ b)/m is an
average of increasing functions of the earlier hit vectors in [0,1].
The latter function takes values 0, μ, 1 on zero, one and multiple
hits. The covariance argument of RadiusCovariance applies to bounded
increasing functions by the same centered product expansion. Its
average conditional variance bound is R/4 for either average, including
the diagonal.

Define

    P(x,z,w) = (x−z+sqrt((x−z)²+w²R/4))/2.

For an average scaled by w with conditional mean at most x, the
expected positive part above z is at most P by Cauchy–Schwarz
conditionally, monotonicity in the mean, then Jensen on the variance.
The expected contributions divided by m are therefore at least

    A    u − P(u,z,1)
    C    λgu − P((1+λ)U,z,1+λ)
    E    μgv − P(U+μV,z/2,1).

For A use that x−P(x,z,1) is increasing and the mean is at least u.
Replace negative bounds by zero. The checker uses λ near
min(1,z/U−1) and μ near min(1,(z/2−U)/V), with the corresponding
flag charge bounded above in expectation by mU and mV. Disabled
kinds contribute zero. For s use n Pr[Bin(t,l)≥2] and for T+2s
use tm(1−(1−l)^(t−1)).

Run `python radius_hermite.py` with assertions enabled. Both L0 tests
use t=850, q=.79, r=.00372. L1 uses t=4150, q=.724, r=.000731.
The expected score lower bounds are 844,039, 1,107,264 and 322,990
bits. On repeated samples the same combinatorial expression is at
most 128tm since the log prior is nonpositive, β<2, s ≤ tm and B+J ≤ K.
Their contribution is below one bit by the checked
collision bound. Thus some distinct sample scores above 280 whenever
γ reaches the row threshold. Union over the three trials.

The argument leaves lists with many different slopes unresolved.
It does not imply a smaller ordinary agreement threshold without the
additional hypotheses or justify a change to the proof format.

## Consequence for the location matrix

In the three rows respectively, some distinct sample at the same t
has at least 4,412,367, 4,923,153 or 558,665 independent columns in
the location matrix B of [RadiusJacobian](RadiusJacobian.md), before
quotienting by the coefficient columns. Indeed with replacement the
expected number of sites with differing slopes on the first two hits
is at least

    Pr[Bin(t,l)≥2] sum_j (1−γ_j)
      ≥ Pr[Bin(t,l)≥2] n (1−g)/(1+δ).

The second inequality uses y_j ≤ (1+δ)m/n and γ < g. The checker
rounds this down. Repeats contribute less than one site, so integrality
gives the claimed floors on some distinct sample. Choose a common
scalar projection preserving each of those finitely many nonzero
differences. The columns have disjoint row supports, each with a
nonzero entry. This guarantee alone does not bound the intersection
of their span with the image of the coefficient matrix.

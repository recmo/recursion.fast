# Conditioning on a region with few missing marks

For the random L0 domain of [RadiusVariation](RadiusVariation.md),
put n = 12,582,912, k = 24,838, m = 66,771 and M = 2³¹. Use the same
common table, distinct polynomial tuples of degree below k and distinct
locations on the union of the marks. All choices except the domain
can follow the evaluation draws.

Except with probability at most 32 · 2⁻²⁸⁰, every group of M labels
with divergence D ≥ 1.457 bits has total variation V > .195. In
particular this excludes the high-divergence, V ≤ .192 case left in
RadiusVariation. The conclusion uses the divergence condition. A set
of popular sites alone would not ensure the required distribution
of marks on the remaining sites.

## Locating the region and controlling the rest

Suppose D ≥ 1.457 and V ≤ .195. Let y be the mark frequency under
uniform sampling in the group and p = m/n. Write R for the sites
with y > .56, b = |R|, h_U for the number of marks of U in R and
h for its mean. Define

    e = Σ_{j outside R} (y_j−p)₊ / m,
    z = (b−h)/m.

The gap in the variation bound from RadiusVariation satisfies

    7.599 V − D ≥ .8 e + z.

Indeed at frequencies up to p the divergence contribution is
nonpositive. Above p the difference before dividing by m is the
concave function 7.599(y−p) − y log₂(y/p). At p it vanishes, at
1 it is nonnegative, and at .56 it is at least both .8(.56−p)
and 1−.56. Use the two chords on either side of .56.

Consequently e ≤ .024805/.8 < .032. Take the interval [l,u] of
width .001 containing e in the partition starting at zero. Put

    Z = .024805 − .8l,
    B = ceil(m(.195−l+Z)/(1−p)),
    H = floor(m(1.457−6.799u)/(7.599(1−p))),
    J = ceil(m Z).

Then b ≤ B, h ≥ H and b−h ≤ J. Indeed V−e = (h−pb)/m, so
b(1−p)/m = V−e+z and h(1−p)/m ≥ V−e ≥ (1.457−6.799e)/7.599.
For every label select any w = m−B marks outside R, once for all
samples. Their new frequencies x satisfy

    Σ x_j = w,      Σ (x_j−p)₊ ≤ m u.

## A dimension bound with a different number of free coefficients per label

Use t = 520 ordered labels. Describe R and the inside mark sets, then
condition on the evaluation locations in R for this fixed description.
A separating scalar projection exists as in
[RadiusDimension](RadiusDimension.md). Allow one scalar table value
per site of R. Conditional on these values, label U interpolates
through its h_U specified matches with k−h_U free coefficients.
All forms are linear in the table and free coefficients. Here B < k
in every interval. The parameter count is

    K = b + Σ_U (k−h_U) ≤ B + tk = Kmax,

where the sum is over sampled slots. There is no need to identify a
set of marks common to every label.

For the selected outside marks use the [RadiusTrim](RadiusTrim.md)
rule with d = k−B. Keep the first two hits at each multiply hit site,
discard singletons, and for each slot retain any min(d,L) of its L
later hits. Write s for the number of multiply hit sites, A for the
sum of retained late counts and T for the sum before trimming.

The outside location codimension is at least s+A−K. First adjoin the
b table values. Proceed in order, adjoining each polynomial. Each
retained late hit gives a known value at a location algebraic over
earlier coefficients by the two earlier hits and separation. All these
locations are distinct from each other and the inside sites. The slot
thus contributes at most k−h_U−min(d,L) new parameters by interpolation.
This is nonnegative because d ≤ k−h_U. At the end all s locations are
algebraic. The weighted slice argument of RadiusDimension applies to
the outside equations, linear in the parameters and of location
degree below k. With W = 100,000, F ≤ log₂(2⁶⁴/(k+W)) and
G ≥ log₂(1+k/W), the fixed-pattern probability is at most

    (Kmax+1) 2^[−F(s+A−K)+GK].

For nonpositive codimension use the trivial bound. This holds
uniformly over the conditioned locations. Invalid descriptions with
repeated required locations can be discarded.

## Score and priors

Choose b uniformly from 0 through B, then the b sites uniformly.
Give each inside mask independent bits of probability 7/8. A lower
bound on the expected inside log prior is

    −log₂(B+1) − B log₂ n + t(B log₂(7/8) − J log₂ 7).

Outside, use the trimmed prior of [RadiusBlend](RadiusBlend.md)
with support probability .62 and conditional mask rate .0026.
Use its c_s and c_b with β rounded down from log₂ binom(w,d)/(w−d).
The score from outside hits is

    c_s s + c_b A + β(T+2s).

The multiplicity argument still holds because all retained late
counts are clipped at d. Add the actual inside log prior or its
pointwise lower bound, n log₂(.38), −(F+G)K and −log₂(Kmax+1).
Under independent sampling the expected K is at most B+t(k−H).
The score is defined even for repeats and bounded above by 100tm
using s ≤ tm/2, A ≤ tm, T+2s ≤ tm and the checked coefficients.
Subtract 100tm binom(t,2)/M from the expected score to pay for
nondistinct samples. A remaining expectation above 280 gives a
distinct sample scoring above 280. As in RadiusTrim, the prior
weighted sum over realized patterns divided by their probability
bounds has mean at most one. A union over the 32 fixed trials
suffices, including all possible R and inside marks.

## Averaging the lost overlap bound

Write X_U for the w selected outside marks of U and δ_U = b−h_U.
Two distinct labels share at least b−δ_U−δ_V marks inside R. Hence

    |X_U ∩ X_V| ≤ k−b + δ_U + δ_V.

Relative to d the additional overlap is at most B−b+δ_U+δ_V.
Its mean is at most B−H+J since B−b+2(b−h) = B−h+(b−h).
For repeated identities add w to the bound.

At a site of frequency x write u_i(x) = Pr[Bin(i,x) ≥ 2] and
v_i = u_i(1−u_i). Use E_* for site weights x/w. After i earlier
independent draws let L be the late count of an independent label U.
By the covariance bound from RadiusTrim, the mean conditional
variance given U is at most

    E_{U,V} Σ_{j in X_U ∩ X_V} (v_i(x_j)/x_j) |X_U ∩ X_V|,

where V is another independent label. Indeed expand the variance
over ordered pairs of sites, apply the geometric-mean covariance
bound followed by arithmetic mean, then express the joint-hit
probabilities by sampling V. For the d term this gives wd E_* v_i.
For the δ_U term first average the sum over V, leaving
δ_U Σ_{j in X_U} v_i(x_j) ≤ w δ_U/4. The δ_V term is symmetric
and the constant B−b costs at most w(B−b)/4. On repeats the extra
term costs at most wn/M by summing x_j(v_i(x_j)/x_j) over sites.
Jensen on the conditional mean now gives

    E (L−d)² ≤ E_* Q_i(x),
    Q_i(x) = (w u_i−d)² + wd v_i + w(B−H+J)/4 + wn/M.

For a positive tangent parameter a_i this gives

    E min(L,d) ≥ E_* [(w u_i+d)/2 − a_i/4 − Q_i/(4a_i)].

The checker chooses the parameters near the square roots at x = .8p.
Sum over i from 1 through t−1 for A. For s use w E_* [u_t/x],
and for T+2s use tw E_* [1−(1−x)^(t−1)].

## Verification

Run `python radius_core.py` with assertions enabled. It subtracts the
280-bit reserve and repeat charge and adds the following correction
to the site integrand, in units of tw bits, for j = 1000l.

    (2.620 + .005j) (w/(nx) − 1) + 18 ((1−p/x)₊ − m u/w).

Its mean is nonpositive by the outside frequency constraints.
The checker proves strict positivity by interval subdivision. It
bounds u_t/x from below using the lower endpoint in the numerator
and the upper endpoint in the denominator. The tangent is concave
in u_i because d ≤ w, so endpoint bounds suffice. For the interval
touching zero the positive-part term uses zero. The binomial
recurrence and logarithms are directed as in RadiusTrim and
RadiusBlend. Each of the 32 output rows gives the interval index,
B, H, J and the number of visited frequency intervals.

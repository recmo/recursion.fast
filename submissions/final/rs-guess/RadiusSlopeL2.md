# A derivative test at 230 marks

Use the [slope rules and spread notation](RadiusSlope.md) with
n = 2,621,440, k = 101, m = 230, t = 39,000 and p = m/n. Fix at
most 2^(64t) rules before drawing the sites. For example, take all
constant corrections, one draw-field scalar per slot.

For a uniform label let yⱼ be its probability of marking j and yⱼₗ
the joint probability for two sites. For averaging only we may
independently thin marks to any marginals 0 < vⱼ ≤ yⱼ on used
sites. Leave unused sites at zero. Write ρⱼₗ for correlations after
thinning, zero for constant bits, and Hᵢ(v) = Pr[Bin(i,v) ≥ 2].
Require a choice with

    S = Σⱼ Hₜ(vⱼ)/n ≥ .855,      Λ = Σ_{yⱼ>0} (yⱼ/vⱼ)/n ≤ 1000/999,
    R₀ = Σ_{j≠l} yⱼₗ (ρⱼₗ)₊ / m² ≤ .0045 − 1/m.

This includes uniform thinning to .999p with R ≤ .0045, since the
diagonal then contributes 1/m. Without thinning Λ ≤ 1 and sites
may be unused. For example, the uniform distribution on m-subsets
of n−⌊n/1000⌋ sites has R₀ = 0 and meets the coverage condition.

**Claim.** Except with probability at most 2⁻³¹⁰, every such finite
list of size N > 2⁷⁶ admits an ordered sample of t distinct labels
on which each rule fails on at least 1,967 later hits. Here the rule
predicts derivatives of the original polynomial tuples. This proves
the target list cap for spread lists with perfectly predictable
derivatives. The unrestricted case remains open.

The extra ingredient on L2 is that recording enough correct predictions
identifies a label. This lets us count many samples against one fixed
table. Changing the polynomial realization for each sample would
invalidate that count.

## Counting records

Use base-two logs. Set Q = 2⁶⁴, W = 18, F = log(Q/(k+W)),
P = log(Q/W), r = 2p/5, O = log(r/(1−r)), D₀ = log((1−p)/(1−r)).
As in the slope test choose a rule uniformly and sample hits at rate
p through the second hit and r thereafter. Collapse zero or one hit
to an empty site of probability e = (1−p)^(t−1)(1+(t−1)p).
Reveal each location on its second hit, aborting on collisions.

Write dᵢ for the number of second hits in slot i+1, Lᵢ for the
number of later hits there, s = Σ dᵢ and J = Σ (i−1)dᵢ. Let U
count sites hit at least once, singletons included. Define

    Aᵢ = min(k,2Lᵢ+dᵢ),     K = (t−1)k,
    g(x) = F min(2x,k) + O min(x,51) + log binom(max(x,51),51),
    Z = (n−s)log e + s(F+2 log p+(t−2)log(1−r)) + D₀J − PK
        + Σ [g(Lᵢ)+(P−F)Aᵢ] + 76(t−(U−s)/130).

For a sample and a rule, let Lᵢ′ count successful later hits and
E = Σ(Lᵢ−Lᵢ′). Keep the first two hits everywhere and choose any
min(Lᵢ′,51) successful later hits in each slot. These choices give
the binomial factor in g. The experiment aborts above 51 later hits.

Before the fresh locations of a slot, impose value and predicted
derivative at each chosen later hit. On the new coefficients the
rank is Bᵢ = min(2Lᵢ′,k) by divisibility by the product of squared
linear factors. With Aᵢ′ = min(k,2Lᵢ′+dᵢ), the first Aᵢ′−Bᵢ fresh
equations are independent by the same divisibility argument with
additional simple roots. Use the [fresh rank test](Radius.md#1-charge-rank-only-when-a-location-is-fresh)
on all remaining second hits. The expected total weighted mass is
at most one. A surviving sample earns at least

    F(s + Σ(Bᵢ−Aᵢ′)) − P(K−Σ Aᵢ′)

bits from the rank test. Combining with the mask probabilities gives
Z with Lᵢ′ and Aᵢ′ in place of Lᵢ and Aᵢ, omitting the 76 term
and paying at most 64t bits for the rule. In particular
the extra i−1 misses before the second hit cost (i−1)D₀ in log mass.

Fix the list, marks and table. For one record reconstruct slots in
order. A slot with at least 101 recorded sites is determined by the table.
A slot with 51 recorded later hits is determined by their values and
the derivatives predicted from already reconstructed slots. Every
other slot has at least 130 omitted hits and no trimming at 51.
Those omissions must be singleton hits or prediction failures.
The record specifies the number q of slots requiring a choice,
so it represents at most N^q samples. In each compatible sample
130q ≤ U−s+E, since exactly U−s sites are singletons.

Take E₀ = .00075 n. Allocate a fraction N^(−q) of each record to
each qualifying distinct sample, choosing one successful rule per
sample. This allocation uses only q from the record, even when U
varies among samples. Relative to uniform iid sampling it earns
at least 76(t−(U−s+E₀)/130) bits for E ≤ E₀ since the bracket is
positive. Erasing a successful hit loses at most 2F+O in g and
2(P−F) in the rank term. Indeed the successive slopes of g are
2F+O, then F+O, then log(x/(x−51)) for x ≥ 52, in decreasing order.
Including multiplicity the loss is below 120 bits per failure.

Consequently, if more than 2⁻²⁰ of iid samples are distinct with
Z > 1.05 n, and each has a rule with E ≤ E₀, total weighted mass
exceeds 2³¹⁰ since

    1.05 n − 64t − 120 E₀ − 20 > 310.

Markov excludes this simultaneously for all lists outside the stated
exception. It remains to prove the sample fraction.

## Averaging over unequal frequencies

Take chords of g at 0, 50, 51, 75, 105, 145, 185, 230. The lower
bound on g(L)/m is the final slope β times L/m plus a sum of
min(L/m,a) at the interior nodes divided by m, weighted by the
drops in slope. The linear term uses Σ Lᵢ = tm−U−s exactly.
By concavity E U/n ≤ 1−(1−p)^t. After including the linear term
a second hit still contributes positively even in the last slot,
since F+2 log p+(t−2)log(1−p) > β. Thus the combined s and J terms
are bounded below using thinned hits. Their counts satisfy
E s′/n = S and [E J′/n ≤ .39t](RadiusCoverage.md#time-of-the-second-hit).

For the clipped terms keep the current label intact and thin only
the i predecessors. Use d = 1 for Lᵢ/m and d = 2 for (2Lᵢ+dᵢ)/m.
The reduced quantity X is an average over the current marks of
functions of the predecessor count, respectively the indicator of
at least two and the count capped at two. Their means are

    zᵢ(v) = d − (1−v)^(i−1)(d+(i−d)v),     z₀(v) = 0.

Condition on the current label. Write μ for its average of these
means and r₀ for the sum of positive off-diagonal correlations on
its marks divided by m². Thus E r₀ = R₀. By the [one-draw covariance
bound](RadiusSlope.md#getting-the-sample-by-averaging),

    Var(X | label) ≤ μ(d−μ)/m + r₀ d²/4.

Indeed each diagonal variance is at most z(d−z), concave in z.
Each off-diagonal covariance is at most the positive correlation
of the retained bits times d²/4.

For an interior threshold a define

    D(z) = √((z−a)²+z(d−z)/m),     C(z) = (z+a−D(z))/2.

Completing the square gives D² = (1−1/m)(z−c)²+h² where

    c = a+(2a−d)/(2(m−1)),     h² = (4ma(d−a)−d²)/(4m(m−1)) > 0.

Use Cauchy–Schwarz on |X−a| and then concavity in μ of the resulting
bound with r₀ fixed. The root is a norm of an affine vector. Moving
the average inside and using √(D²+u) ≤ D+u/(2D) gives

    E[min(X,a) | label] ≥ average over its marks of
                         [C(zᵢ(v)) − r₀ d²/(16D(zᵢ(v)))].

## Two bounds for the sum over slots

**Correlation cost.** Use 1/D ≤ 1/h except for the two largest
weights, at d = 1 and a = 50/230 or 51/230. There the mean of
1/D over the t slots is at most 20 for every v. To see this,
put f(x) = 1−(1+x)exp(−x). For 0 < v < 1 and i ≥ 1 we have

    f((i−1)v) ≤ Hᵢ(v) ≤ f(iv/(1−v)).

The lower bound follows from the binomial formula, the upper from
the capped counts used for J. If f(l) < a−g and f(u) > a+g then
|Hᵢ(v)−a| ≤ g requires l/v−l ≤ i ≤ 1+u/v. Intersect with [0,t)
to get at most t(1−l/u)+3 indices, splitting at u/v = t.
For v = 0,1 neither band is visited.

| g | l | u | Fraction at most | 1/D outside at most |
|---|---:|---:|---:|---:|
| .04 | .76 | 1 | .25 | 22 |
| .10 | .58 | 1.16 | .51 | 10 |

The last column uses |z−c| ≥ g−|a−c|. Everywhere 1/D ≤ 37,
so the mean is at most .25·37+.26·22+.49·10 < 20. After summing
over slots we may therefore replace r₀ by R₀ in the total cost.

**Main term.** For each d combine the increasing concave functions
C with their positive weights, including P−F at d = 2, a = k/m.
Take chords of the combined function on [0,d]. Each drop in slope,
including the drop to zero at d, multiplies min(z,b) at that knot b.
For v > 0 we use

    v Σ_{i<t} (b−zᵢ(v))₊ ≤ 2bv + M,
    M = d+1−(d−b)(x+1+1/(d+x)),    d−(d+x)exp(−x) ≤ b.

Indeed zᵢ(v) ≥ d−(d+(i−1)v)exp(−(i−1)v) for i ≥ 1.
Charge the first two slots at bv each. As in the [telescoping
argument](RadiusCoverage.md#one-clipping-bound-for-all-slots), the
remaining deficit is bounded by the maximum over w ≥ 0 of

    d+1−(d−b)w−(d+1+w)exp(−w).

At the stationary point substituting the derivative equation
gives M with the exact root in place of x. A lower bound x on
that root increases M. For b = d the supremum is d+1.
Averaging with the original weights yⱼ and dividing by n gives
the contribution of this minimum at least p(t−2)b−ΛM.

[The rational check](radius_slope_l2.py) uses x = .05,.10,…,2
and 2.5,3,4,6 for both d. It rounds knots up, chord heights down,
and checks decreasing positive slopes. It rounds F down and P up
since min(2Lᵢ,k) ≤ Aᵢ and Σ Aᵢ ≤ K. The result is E Z/n > 1.06.
Always Z/n < 500 since g(Lᵢ)+(P−F)Aᵢ ≤ 64k+m. Therefore
Pr[Z/n > 1.05] > .01/500. Subtracting binom(t,2)/2⁷⁶ for
repeated labels leaves more than 2⁻²⁰ as required.

## Larger lists

The [extra BEEP samples](RadiusBEEP.md) permit a simpler argument
at higher list caps. Keep Λ ≤ 1000/999. Let b be the list exponent
and allow up to 2^(64dt) rules fixed before the draws. In particular
one polynomial of degree below d per slot gives that many rules by
the construction in [the slope test](RadiusSlope.md).

| b | Minimum S | Maximum R₀ | d | Lower bound on E Z/n |
|---:|---:|---:|---:|---:|
| 116 | .845 | .00035 | 1 | 1.067 |
| 156 | .855 | .00020 | 2 | 2.080 |

Both rows give the same conclusion of at least 1,967 failed predictions
per rule in a common distinct sample, for lists above 2ᵇ. The exception
is 2⁻³¹⁰ for each fixed library. Use b in place of 76 in Z and in the
multiplicity argument. The loss per failure stays below 120 even at
b = 156. The library costs 64dt bits.

Use **only** 1/D ≤ 1/h for the correlation cost. The two bands can
be omitted. Put S₀ = .855 and r = .0045−1/m. With that simpler cost
the original mean estimate exceeds 1 at b = 76, S = S₀, R₀ = r.
The dependence on the three parameters gives the following bound
for 76 ≤ b ≤ 156,

    E Z/n > 1 + .014(b−76) − 33(S₀−S)₊ − 820(R₀−r)₊.

Indeed at S₀ the coefficient of b is at least
t/n−(1−(1−p)^t−S₀)/130 > .014. At the new b the coefficient of S
is positive and below 33. The sum of the reciprocal-root penalties
including pt is below 820. These are rational checks in the same
script. At both rows the result exceeds .96d+.10. Use .96d+.09
as the score threshold. The same .01 margin suffices to exclude
repeats and the threshold pays for the enlarged library.

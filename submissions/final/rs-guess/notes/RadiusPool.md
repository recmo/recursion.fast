# Equalizing the hit probabilities of a larger set of marks

Take n = 2,490,368 independent uniform draws from a set of 2⁶⁴ distinct
field elements. Each label is a distinct tuple of polynomials of degree
below k = 101 marking m = 515 matches against one common table. Require
distinct evaluation points on the union of the marks. All choices of
labels, table and marks can follow the draws.

Outside probability **981 · 2⁻²⁸⁰**, there are at most **2⁷⁶**
such labels. The unrestricted marked radius increases from 99.97872%
at 530 agreements to **99.97932%**. The protocol separately allows
20 positions for repeated evaluation points.

Use the sublist in [RadiusTop](RadiusTop.md). Its size M is at least N,
and its fractional prefix covers b = 1.334 k marks on average. Every
label has at least k marks of frequency at least θ, the last frequency
in this prefix. Write y for the site frequency and E_* for the site
average with weights y/m. As before all inequalities are for this
single sublist across all trials.

## A lower bound using sites beyond the prefix

Sample labels independently and uniformly from the sublist. Condition
on the current label U. For i predecessors write L for the number of
its marks hit by at least two predecessors. The rank calculation needs
a lower bound on E min(L,k). Selecting just k frequent marks gives
one such bound. We can also use the other marks to fill unused places
when some of those k miss.

Choose a threshold w in [10⁻⁸, θ]. Let s count the marks of U with
frequency at least w, so k ≤ s ≤ m. In this calculation alone, erase
hits of predecessors equal to U. A remaining hit at a chosen mark j
now has probability y_j − 1/M ≥ w − 10⁻⁸ since N ≥ 10⁸. Independently
thin each hit to make its marginal probability exactly w − 10⁻⁸,
taking no hits if the target is zero. Different predecessor rows are
still independent. One row hits at most k sites by the polynomial
root bound. The actual counting experiment uses all the original hits.

Let z be any lower bound in [0,1] on the probability of at least two
successes in Bin(i,w − 10⁻⁸). By further thinning the common rate
we may take that probability to be z exactly, by continuity. Let X
count the marks with at least two thinned hits. Then X ≤ L and

    E[X | U] = sz,      Var(X | U) ≤ ks z(1−z).

For completeness, write p for the final common rate and q_jl for
the chance a row hits both sites. The cases p = 0 or 1 are deterministic.
For a pair with positive correlation, expand each two-hit event
in products of the standardized indicators over the i rows as in
[RadiusCovariance](RadiusCovariance.md). A common nonempty subset of
size h contributes the square of its coefficient times the correlation
to the power h. The correlation is at most q_jl/p. A nonpositive
correlation gives nonpositive covariance, since the conditional
expectation of one event decreases in the other site's independent
row indicators. Thus the covariance is at most z(1−z) q_jl/p.
Summing uses Σ_l q_jl ≤ kp, including the diagonal.

Put g = s−k. Two lower bounds on the conditional clipped count are

    R₁(s) = kz + min(k,g) g z(1−z)/s,
    R₂(s) = (sz + k − √((sz−k)² + ks z(1−z)))/2.

For the first, on 0 ≤ x ≤ s check the two sides of x = k separately
to obtain

    min(x,k) ≥ kx/s + min(k,g) x(s−x)/s².

The variance estimate gives E[X(s−X) | U] ≥ sg z(1−z). The second
bound follows by Cauchy–Schwarz on the absolute deviation from k.

Take any affine minorant c + d s of max(R₁,R₂) on the integers
k through m, with d ≥ 0. Averaging over U now gives

    E min(L,k) ≥ c + m d E_* 1[y ≥ w].

This counts extra sites on either side of the prefix boundary.
The threshold can differ for every predecessor count. No comparison
of two sampled labels' entire frequency profiles is required.

## Rank and score

Use the same trimmed masks as RadiusTop. In its top-k estimate
use the lower endpoint probability for both the baseline and the
pivot. Every selected prefix mark has at least that probability,
so the nonnegative bonuses and the bound on trimming excess weights
remain valid. For every count use one of that estimate, the quadratic
of [RadiusCut](RadiusCut.md), or the affine estimate above.

Apply [RadiusForcedPairs](RadiusForcedPairs.md) to each fixed mask.
If B sums the clipped late counts, A sums the clipped counts with
at least one predecessor, r counts multiply hit sites and K = (t−1)k,
the rank credit is

    F (r + B − K) − G (K − A),

where F rounds log₂(2⁶⁴/(k+W)) down and G rounds log₂(1+k/W) up.
For r+B < K this is nonpositive and the trivial probability bound
suffices. Otherwise the rounding is conservative. The original
log₂(K+1) debit is retained.

On a cutoff band starting at l > 0, choose the k hottest prefix
marks of each current label. Each has probability at least
1−(1−l)^i of a previous hit. Summing from i = 0 through t−1 gives

    E A ≥ k [t − (1−(1−l)^t)/l].

Use zero for l = 0. Replacing a duplicate label costs at most m
units of A since each deleted hit can remove only one nonfirst hit
and additions cannot decrease A. The checker pays six extra bits
per deleted mark, using G ≤ 6. The baseline repair, interpolation
and identity counts are those of [RadiusIdentity](RadiusIdentity.md)
and [RadiusAdaptive](RadiusAdaptive.md).

## Finite certificate

Run `python radius_blend.py 2 --pool` with assertions enabled and a
C compiler. The [driver](../radius_blend.py) and [kernel](../radius_clip.c)
check [these trials](../radius_pool2.json). Use β = .877.
For a width w₀ of the fractional prefix put x = w₀/b. The lower
bound N on sublist size is the integer part of 2⁷⁶ (m x₀/n)⁴ for
each range's lower endpoint x₀. Every range covers all of [0,1]
in θ. The upper endpoint can be shared with the next range.

| Range of x | N | Bands | Trials | Trim trials using the pool |
|---|---:|---:|---:|---:|
| 1 to 2 | 138,182,955 | 35 | 81 | 10 |
| 2 to 42 | 2,210,927,289 | 38 | 164 | 84 |
| 42 and up | 429,983,350,286,355 | 100 | 736 | 533 |

In the run-length encoding, a parameter d below −D at scale D = 10⁸
selects a pool. Multiply the lower cutoff endpoint by (−D−d)/D
and round to the nearest grid point to obtain w. The checker rounds
the binomial tail down to a multiple of 10⁻⁴ and computes the two
bounds at each integer size. It uses the slope from kz at size k
to the rounded lower estimate at size m, rounding the slope down
and minimizing the intercept over all sizes. The step at w earns
its credit only if the entire site interval is at or above w.

For example, the final range's band [396421,409360] in units 10⁻⁸
has normalized lower bound .010795. Replacing just the pool parameters
with zero gives −1.27107 for these trial weights. The combined count
with [L0](../Radius.md) and [L1](../Radius.md) is 9,088 trials.

## Joint size estimate

Run `python radius_move.py --pool --extra`. The two independent
200,000-sample holdouts use 14/11/9 draws, 64,000 / 5,600 / 515
marks and 71,827,453 commitment permutations. The L2 ticket rises
to 51,468,848,357,923. Minimum widths stay at 230/234/233 bits.
In the geometric model, mandatory exhaustion is below 7.97 · 10⁻¹⁷.
The tail at 28.3 million trials is below .000073984 for mandatory
work and .000250037 with the same 22/23/25 optional window limits.

| Seed | Mean bytes | Mean trials | p99 trials rounded up |
|---:|---:|---:|---:|
| 571019 | 34,216.16 | 22,517,237 | 27,239,970 |
| 820173 | 34,216.63 | 22,522,549 | 27,239,590 |

The mean falls by 17.07 bytes from RadiusRungs to **34,216.39**,
still 1,448.39 above 32 KiB. Neither holdout reached the target.
The individual one-draw screens from `python radius_move.py --pool`
are 45,077 / 3,906 / 239 marks at the same domain lengths. These
are model outputs. Verifier and secure-step times remain unmeasured.

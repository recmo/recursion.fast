# A larger middle-layer radius by grouping consecutive labels

Draw n = 6,029,312 independent uniform points from a set of 2⁶⁴
distinct field elements. Except with probability at most 41,451 · 2⁻²⁸⁰,
every common table has at most 2⁷⁷ distinct polynomial tuples of degree
below k = 1,556 marking m = 6,200 agreements each, with distinct
locations on the union of marks. All choices of table, labels and
marks may follow the draws. At the same n this raises the marked L1
error fraction from 99.88473% at 6,950 matches to **99.89717%**.

## The sampling and rank arguments

Use the full-simplex maximization from [RadiusMoments](RadiusMoments.md)
with η = .156, N = 2²⁶, a = k/m and p = m/n. The two endpoint comparisons
for excluding heavy atoms are now

    log₂((a+1/N)/p) < 51η,     log₂((a+1)/p) < 77η.

The checker verifies both by integer logarithms. We have N > m and
6η ≤ 1. Thus the same proof bounds ln E_w exp(E_U z) above by
6 ln E_* exp(z/6), where * gives site j mass y_j/m for mark
frequency y_j. The conditional bounds for clipping at a use λ = 6 ln r
and the sixth power of the Bernoulli generating function. Round
the two powers of r upwards using 6a ≤ 151/100 and 6(1−a) ≤ 9/2.
The quadratic minorants in the checker use the original 10⁻⁴ grid
and the new η for the second moment. Zero-frequency sites are
omitted in expectations throughout.

Apply the fixed-pattern probability bound of
[RadiusForcedPairs](RadiusForcedPairs.md) with its forced rank
increments, using the site priors of [RadiusPrices](RadiusPrices.md).
The sequential exposure already bounds the expected weighted sum by
one. No extra rank fee is needed. In a slot with i predecessors let
X_i be the fraction of marks hit at least twice among the predecessors
and Z_i the fraction hit at least once. Write b(x) = min(x,a).
The contributions B and A in the rank bound sum m b(X_i) and
m b(Z_i), respectively.

For this layer the optional trimming improvement is .89 m g(X_i),
where

    g(x) = (1−a)(x−b(x)) − (x−a)².

The checker verifies the binomial inequality at every integer count
from k through m by summing the logs of consecutive ratios from the
nearer endpoint. Below k the correction is nonpositive. As before,
the 160-bit repeat debit covers an extra two bits per deleted hit
since the slope of g is at most one. Repeated labels can be replaced
by unused labels carrying no marks. The repeat debit is applied to
the ungrouped score before taking any grouped lower bound.

## Consecutive slots

A trial can use up to 6,200 labels. Only 264 different predecessor
counts need clipping bounds. The strictly increasing list in
`radius_stride_starts.json` starts at 1. Append 6,200 and call
each pair of consecutive entries l,h. Trial length t must be an
entry, and it uses exactly the groups [l,h) through h = t. The
first slot has zero contribution to both clipped counts.

Couple all counts using the same independent current label and
a single sequence of predecessors. This preserves the marginal
law for each slot, which suffices for the expectation of the sum.
Both X_i and Z_i increase weakly with i. The two clipped counts
therefore admit their left endpoint as a lower bound. The extra
term requires care. The slope of g is at least −(1−a) on both sides
of a, so for l ≤ i < h,

    g(X_i) ≥ g(X_l) − (1−a)(X_h−X_l).

An additional independent predecessor can always be drawn for
the comparison at h = t. Write u_i(y) = Pr[Bin(i,y) ≥ 2]. The mean
of the last difference is exactly E_* (u_h−u_l). The checker
subtracts this allowance whenever the group enables the extra term.

As in RadiusForcedPairs the combined coefficient of b(X_l) must
remain nonnegative after subtracting .89(1−a) when applicable.
The checker verifies this before applying the clipping minorant
and the centered second moment upper bound for X_l. The coefficient
on b(Z_l) is also nonnegative. Multiply by h−l and sum. The site
contributions still use the full trial length t.

## Interval check

For each frequency interval [v,w], we need the zero- and one-hit
probabilities only at group boundaries and up to two counts earlier.
Use exact binomial convolution with outward rounding. For independent
groups with probability pairs (a,b) and (c,d), the combined pair is
(ac,ad+bc). Split a group into halves recursively, caching repeated
sizes. Upper bounds at v give a lower bound on both hit tails at v,
and lower bounds at w give their upper bounds at w. The tails
themselves are increasing. Each probability uses scale 2 · 10⁹,
so even the sum of two products plus the rounding allowance fits
in a signed 64-bit integer. For the upper endpoint of the full
trial's companion count the checker retains the harmless additional
t−1 units from the old recurrence.

For the conditional variance term of [RadiusSpectral](RadiusSpectral.md)
use the following functions of y, with u the appropriate hit tail.

    One previous hit required     u y (1−y)^(i−1)
    Two previous hits required    u y (1−y)^(i−2) (1+(i−1)y),    i ≥ 2

The latter term is zero at i = 1. Bound the power of 1−y at v and
all other factors at w. The product of the power and the last
factor need not be decreasing. The checker verifies a product bound
before multiplying by the last factor. Group-weighted sums are safe
since the multiplicities sum to at most 6,199 and each scaled
clipping estimate has magnitude below 2 · 10¹³, as in RadiusForcedPairs.
The final score uses Python integers.

The outer intervals cover [0,51 · .16] for the mean log₂(a/y),
in units of 51/400. They cover all possibilities since the mean
is nonnegative and at most log₂(a/p) < 51 · .156. The inner
splits use the two-hit means at the group starts. For each of the
6,185 leaves, nonnegative combinations of the trial rewards
and constraints give a strictly positive lower bound over the
frequency grid with interval refinement. This yields a trial above
the required 280-bit threshold. Markov's inequality and a union
bound give the stated exception probability.

Of the 41,451 trials, 31,494 use multiple mask rates. Combining
with 8,860 trials from RadiusForcedPairs and 474 from
[RadiusIdentity](RadiusIdentity.md), the three separate allowances
for duplicates give total failure probability at most

    50,785 · 2⁻²⁸⁰ + 3 · 2⁻²⁶⁴ < 4 · 2⁻²⁶⁴.

## Proof size

Keep 15/11/9 draws, 20 extra positions per layer, 16,568 fixed
bytes and 71,827,453 commitment permutations. The L1 ticket threshold
becomes 35,611,116,326,255 and the minimum widths are 234/232/233 bits.
The 384-bit nonce allocation covers 26 optional windows on any ticket.
The exhaustion bound is below 5.60 · 10⁻²². The probability of
exceeding 28.3 million mandatory trials is below 1.27 · 10⁻¹⁴.

Each row averages two holdouts. The larger p99 is rounded up.

| Samples per seed | Windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|---:|
| 50,000 | 25 | 34,836.40 | 22.140 M | 27,244,950 |
| 50,000 | 26 | 34,827.00 | 22.826 M | 28,292,021 |
| 200,000 | 25 | 34,835.80 | 22.115 M | 27,244,093 |
| 200,000 | 26 | 34,826.75 | 22.791 M | 28,291,141 |

At 25 windows the larger holdouts save 105.17 bytes on average
over RadiusForcedPairs and leave 2,067.80 bytes to 32 KiB.
No sample reached the target. At 26 windows the trials approach
the workload reference closely. The individual thresholds for
one fewer draw are now 67,245, 3,962 and 244 agreements. No
native verifier or secure-step timings have been measured.

Run with assertions enabled in this directory.

    python radius_spectral.py --stride
    python radius_move.py --stride
    python radius_move.py --stride --extra

## A conditional route to 14 first-layer draws

This separate experiment in `python radius_bridge.py` assumes the
following marked counts. The first two bounds are open. The L2
bound follows by extending the domain with unmarked draws to the
length in RadiusIdentity.

| Layer | Sites | Marks | Draws |
|---|---:|---:|---:|
| L0 | 14,417,920 | 75,000 | 14 |
| L1 | 4,915,200 | 6,000 | 11 |
| L2 | 2,228,224 | 568 | 9 |

The permutation count stays at 71,827,453. The larger L0 domain
needs a slightly sharper duplicate count. Choose 16 repeat indices
as an unordered subset, process them in increasing order and name
one earlier mate for each. The count is at most binom(n,16)n¹⁶,
below 2⁷⁶⁰ on all three layers. The probability for a fixed choice
is 2⁻¹⁰²⁴ by conditioning in order.

Here mandatory search alone exceeds 28.3 million trials with modeled
probability .009559 rounded up. Reserve optional searches for the
last layer only. Once all mandatory searches have succeeded, use
another window only if the total so far is below 25 windows.
Thus whenever extra work occurs the final count is strictly below
26 · 2²⁰, within the budget. The tail probability is unchanged.

Across two 200,000-sample holdouts the mean decreases from 34,898.67
bytes without optional searches to 34,744.31 with them. The higher
p99 is 27,989,723 trials rounded up. This would save only 91.49
bytes against the 25-window model above, and leave 1,976.31 bytes
to 32 KiB. No sample reached the target. Further progress requires
more than this single draw reduction in the tested layout.

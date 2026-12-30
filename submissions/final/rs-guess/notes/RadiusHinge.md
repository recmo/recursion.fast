# A positive-part correction at 70,100 agreements

Let n = 12,582,912 and draw n independent uniform elements of the
field of size Q = 2⁶⁴. Use distinct locations on the union of the
marks. Except with probability at most **6,978 · 2⁻²⁸⁰**, every
common table has at most **2⁷⁷** distinct polynomial tuples of
degree below k = 24,838 marking m = 70,100 matches each. Tuples
over an extension are allowed. The table, marks and labels may
depend on the draws.

The marked L0 radius increases from 99.42780% to **99.44290%**.
This removes 1,900 of the 4,678 agreements separating
[RadiusClosure](RadiusClosure.md) from the 67,322 screen. The
bound covers arbitrary frequency laws, including laws outside
the regions of [RadiusSmooth](RadiusSmooth.md). It retains the
distinctness requirement and the base-field sampling model.

## Suppressing the cost of negative corrections

Assume a larger list. Use the maximizer of the entropy objective
of [RadiusMoments](RadiusMoments.md) with η = .111. Write y for
the marking probability at each site and E for expectation on
positive sites with mass y/m. Set a = k/m, p = m/n and N = 2²³.
The strict endpoint checks in the script give atom size below
1/N on labels. In particular E y ≤ a and E(p/y) ≤ 1.

Consider any real function C of a site with E C ≤ 0. For either
binomial tail u in [RadiusForcedPairs](RadiusForcedPairs.md)
and any g ≥ 0, write μ = E u and x₊ = max(x,0). Use either

    J = (u − g C)₊²
    J = (1 − u − g C)₊² + 2u − 1.

In both cases E J ≥ μ². Indeed the positive part is at least its
argument and its mean is at least μ or 1−μ respectively. Both
lower bounds are nonnegative, so Jensen for the square proves the
claim. Taking a positive part discards the entire square on sites
where the constraint correction overshoots. This improves the
pointwise lower bound wherever that square has negative price.

For each predecessor count i use u = Pr[Bin(i,y) ≥ 2] for the
late count B or Pr[Bin(i,y) ≥ 1] for the forced count A. With
v = u(1−u)y/(1−y) and the upper extension at y = 1, the three
available lower bounds on the expected clipped fraction are
the expectations of the following site functions.

    a u
    (2u + 2a − d − M/d)/4                 for d > 0
    c + b u − h (J + η v)                 for h ≥ 0

Here M = (1−η)J + (η−2a)u + a² + η(1−η)v. The second follows
from the second moment in [RadiusSpectral](RadiusSpectral.md).
The third follows from RadiusMoments with its conditional
quadratic minorants. Reuse the slope and curvature pairs from
RadiusClosure, recomputing the intercepts for these k,m,η.
Power nine works since 9η = .999. Upper bounds on 9a and 9(1−a)
are 3.19 and 5.82. The script checks the minorants with the
original 10,000-interval directed test.

## Combining the correction with repeated shortening

Use the adaptive trial and unequal-rate calculation of
RadiusClosure with the following changes.

1. Use the first 23 auxiliary rows of [RadiusLift](RadiusLift.md),
   including the original nine. Their total is 984 trials. The
   largest available dimension is 23,100. Split the excess range
   [0,m−k] at all their gaps, using only rows already available at
   the left endpoint. On each interval evaluate the chord ratios
   at the right endpoint, requiring the rounded intercept test
   from RadiusLift. The minimum over intervals gives β.
2. With θ rounded down from (log₂(Q/W)−15)/49 as before, price
   positive log-odds shifts with (k−23,100θ)/m. This is a lower
   bound for (k−θj)/L on every shortening branch with L ≥ k.
   Negative shifts keep coefficient one. Pay eight bits per slot
   for the additional branches, including the anchor. There are
   fewer than 32 auxiliary choices. The deletion check retains the
   160-bit bound and the repeat deduction 160 m binom(t,2)/N.
3. Apply the corrected slot bounds above to the same positive
   coefficients for A and B. Use no curvature bonus. After the
   repeat deduction and the 280-bit threshold, each trial's
   expected lower score is nonpositive on the good event, by
   the same Markov argument.

## Covering all distributions

Partition E log₂(a/y) into 23 bands of width 54/200 beginning at
zero. Jensen and E y ≤ a give the lower endpoint, while Jensen
and E(p/y) ≤ 1 give the upper bound log₂(a/p) < 23 · 54/200.
To evaluate the logs, clamp y below by 10⁻¹⁰ and debit 10⁻⁶
in the lower band constraint as in RadiusSpectral.

Use the [sign tree](../radius_hinge_tree.jsonl.gz) with the
RadiusClosure encoding. At each internal node branch on the sign
of the mean of a two-hit tail minus the stored threshold.
The band inequalities and earlier branches supply the choices of
C above, all oriented to have nonpositive expectation. Each leaf
gives nonnegative weights on the constraints and trial scores
normalized by (t−1)k. The directed check proves the resulting
site function strictly positive throughout 0 < y ≤ 1. Its
expectation would be nonpositive, a contradiction.

There are 1,131 leaves and 5,994 trial terms, of which 3,145 use
multiple rates. Adding the auxiliary trials proves the stated
exception bound. Together with [L1](RadiusStride.md) and
[L2](RadiusTop.md) this uses 49,680 trials, below 2¹⁶.

## Reproduction and arithmetic

Run `python radius_spectral.py --hinge` with assertions, NumPy and
GCC. The shared spectral checker verifies the auxiliary chain
(including the unused final row), the quadratic minorants and
the trial prices. [The tree reader](../radius_hinge.py) compiles
[the interval kernel](../radius_hinge.cpp) in a temporary directory
with undefined-behavior traps. It checks all signs and reports
4,445,437 interval evaluations. These are counts of evaluated
cells including cells that needed further subdivision.

The frequency grid has denominator 10¹⁰. Before evaluating [l,h]
split if h > 2l and h > 1/900, to keep the variance enclosure
small. Continue bisecting until the directed lower bound is
positive, failing if a unit interval is unresolved. The first
interval bounds all positive frequencies up to its right endpoint.

* Compute zero and one hits recursively at scale 5 · 10⁸, rounding
  up on the left and down on the right. Convert to monotone tail
  bounds at scale P₀ = 10⁷ by complementing. For the two-hit
  variance term use u y (1−y)^(i−2)(1+(i−1)y) for i ≥ 2 and zero
  for i = 1. For the one-hit term use u y (1−y)^(i−1).
* The positive-part square needs only a lower bound for C.
  A complement square uses the lower endpoint of u inside the
  square and its upper endpoint for the added 2u−1. Use upward
  bounds for J and v, and 2a > η in M. The slot encoding is
  unchanged. Zero chooses the chord, a positive entry the tangent,
  and a negative entry the negated one-based quadratic index.
* The site bracket uses both bounds for Pr[Bin(t,y) ≥ 2]/y
  and t(1−(1−y)^(t−1)), according to coefficient signs.
  At a zero left endpoint the upper bound for the first is
  binom(t,2) h. Binary squaring rounds band logs down at scale
  2²⁴, using reciprocal arguments for upper bounds.
* All slot arithmetic uses signed integers, with 128-bit
  intermediates for large products. The offsets for floor division
  are multiples of the divisor. The constraint magnitudes are
  bounded by 40 in real units and g ≤ 3, giving a positive part
  at most 121. With h ≤ 5 for quadratic curvature, b ≤ 10 and
  tangent d ≥ .03 the offsets keep dividends nonnegative.
  The final weighted quotient subtracts one unit after truncation
  toward zero.

## Modeled cost

Run `python radius_move.py --hinge --extra` for the two holdouts
of 200,000 samples per row, seeds 571019 and 820173. The table
averages the means and rounds the larger p99 up. The layer
agreement counts are 70,100 / 6,200 / 530 with 15 / 11 / 9 draws.
The model charges 71,827,453 commitment permutations. The first
ticket is 323,145,875,558,751 and minimum widths are 236/232/233.
The mandatory tail at 28.3 million trials is below 5.34 · 10⁻²³
and the nonce exhaustion bound below 3.93 · 10⁻³⁴.

| Optional windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|
| 24 | 34,760.15 | 21,837,880 | 26,194,413 |
| 25 | 34,751.27 | 22,554,875 | 27,242,092 |
| 26 | 34,742.68 | 23,266,806 | 28,289,192 |

At 26 windows the mean falls by 14.58 bytes from RadiusClosure.
No sample reached 32 KiB. These estimates leave verifier and
secure-step timing unmeasured.

The one-draw screens in `python radius_move.py --hinge` give
thresholds 67,322 / 3,969 / 244 for a 1% mandatory tail. The
14-draw L0 tail at 70,100 is 7.30%, down from 16.52% at 72,000.
The next L0 target is 2,778 agreements lower.
[RadiusTilt](RadiusTilt.md) gives a repeat bound at that target.

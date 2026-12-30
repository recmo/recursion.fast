# A smaller unconditional certificate

In the [sequential interpolation theorem](Radius.md) one can require
5% more marks on L0 and L1 and use the following witnesses. The field,
random sites, distinctness on the marked support and quantification over
all tables and polynomial tuples are unchanged. The marked radii exclude
the separate allowance of 20 repeats.

| Layer | n | k | Required marks | Marked radius | List bits | Auxiliary + main trials |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 12,582,912 | 24,838 | 67,200 | 99.46594% | 80 | 485 + 326 |
| L1 | 6,029,312 | 1,556 | 5,880 | 99.90248% | 77 | 157 + 270 |

Together with the unchanged [L2 proof](RadiusChecks.md#l2-with-the-same-fresh-rank-test)
at 590 marks and 76 bits, the exception is at most
(485 + 326 + 157 + 270 + 326) · 2⁻²⁸⁰ = **1,564 · 2⁻²⁸⁰**.

## A single rule for dropping a split

At a node let C contain only constraints known to have nonpositive
mean there. Let Fⱼ be any trial integrand from §6, normalized by K.
The crucial distinction is between the trial itself and the lower
estimate of its score. The trial specifies probabilities and prices.
Its slot corrections can be chosen afresh at the node.

For a child correction involving an extra cut D, erase that coordinate
from both correction vectors. In particular with center z use

    R = max(0, u−z−λ·C, z−u−ρ·C),      J = 2zu−z²+R².

For μ = E u, nonnegativity of λ and ρ gives E R ≥ |μ−z|, hence
E J ≥ 2zμ−z²+(μ−z)² = μ². The same clipping estimate therefore
applies on the entire parent. No comparison between the old and
new pointwise scores is required. Erasing a cut can weaken the
estimate, so the parent must pass a fresh sign test.

Gather trials from either child, evaluated using only the retained C.
If some nonnegative λ₀ and weights wⱼ give

    λ₀·C(y) + Σⱼ wⱼ Fⱼ(y) > 0     for all 0 < y ≤ 1,

taking the mean contradicts the trial inequalities and E C ≤ 0.
Replace both children by this leaf and discard every zero-weight
trial. An empty trial set is allowed when the constraints alone are
inconsistent. The same argument widens a band by using its new two
endpoints everywhere, including inside the corrections. The first
collision split is retained in each band so its two denominators
cannot be confused.

This is a sufficient rule. Removing all two-hit cuts at once failed
in the exploratory search. There is no claim of minimality. The final
proof uses only the reduced trees. No induction comparing them with
the old witnesses, optimization result or numerical sample is needed.

## Instantiation

Use p = m/n and a = k/m with the new m throughout. Keep the auxiliary
rows of the original proof in their original order, including only gaps
strictly below 39,162 on L0 or 4,044 on L1. Prove these statements
with the [two-block clipping argument](RadiusBlocks.md). It sums the
variance loss once and uses two secants for a trial of any length.
The last shortening chord
now ends at the new m−k. The old trial slopes are capped again by
the recalculated bound. Use the same powers 10 and 7 for conditional
clipping and the [quadratic chord test](RadiusChecks.md#algebraic-check-of-the-quadratics)
with the new [intercepts](radius_intercepts.json).

The atom and collision estimates in §4 can use different thresholds.
For each layer take d = 1/η and use these parameters.

| Layer | η | Atom threshold T | Tilt threshold T′ | Tilt cut c | N above cut | N below cut |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 1/10 | .371 | .389 | .20 | 295,000 | 14,000,000 |
| L1 | 71/500 | .278 | .278 | .18 | 524,288 | 9,000,000 |

With N from the high side, a + 1/N < T and
max(1,N Tᵈ) < 2ᵇ pᵈ. The same convex endpoint argument gives
wᵤ < 1/N. This lets L0 use 80 bits. The original search used y exp(3(T′−y)).
The [coarse replay](RadiusRationalTilt.md) uses y/(1+3(y−T′)/4096)⁴⁰⁹⁶.
Each choice preserves or increases the geometric mean on the marks
because Eᵤ y ≤ T ≤ T′. On the low side use N_low cᵈ < 2ᵇ pᵈ. The driver checks these
inequalities by clearing denominators and raising to integer powers.

Partition the expected clamped log as in the [main proof](RadiusBand.md). The boundaries below are integer multiples of .27
on L0 or .30 on L1.

* L0 uses 0, 2, 4, 6, 8, 10, 12, 14, 17, 20, 24.
* L1 uses 0, 2, 4, 6, 8, 10, 12, 15, 18, 21, 24, 26, 28.

Within each band the [L0](radius_sparse0.jsonl.gz) and
[L1](radius_sparse1.jsonl.gz) trees give the surviving cuts, trials
and integer weights. Read the files in the same format as the
[original replay](RadiusChecks.md#reproduction-and-scope).

## Verification and cost

Run with assertions enabled from this directory.

    python radius_slots.py --core --sparse --check-groups
    python radius_slots.py --rungs --sparse --check-groups
    python fold_trials.py --sparse

Floating-point linear programming on sampled frequencies was used
to find nonnegative weights, then low-weight trials were removed and
the weights refitted. Two sampled L0 candidates failed the integer
test and were refitted on a finer grid. The files above pass the
[affine endpoint proof](RadiusChords.md) over the full domain.
The commands also check [grouped clipping](RadiusGroups.md) against
the slot calculation. Neither a solver nor old main trees enter replay.

| Quantity | Original L0 + L1 | New L0 | New L1 | New total |
|---|---:|---:|---:|---:|
| Log bands | 52 | 10 | 12 | 22 |
| Leaves | 877 | 180 | 121 | 301 |
| Main trials | 4,803 | 326 | 270 | 596 |
| Accepted frequency intervals | 81,291 | 12,835 | 9,794 | 22,629 |
| Distinct accepted intervals per layer, summed | 1,394 | 796 | 780 | 1,576 |
| Group evaluations at accepted ends | 94,411,278 | 4,703,210 | 5,718,102 | 10,421,312 |
| Compressed main witness bytes | 19,444,808 | 1,531,058 | 1,489,659 | 3,020,717 |

Of 301 leaves, 11 need no trial, 97 need one and 113 need two.
The maximum is six. These counts describe the supplied witnesses.
The general proof only needs nonnegative finite sums.

For Lean the smaller trees remove most repeated evaluations. The
number of *different* recurrences increased, so caching by interval
alone does not achieve the same reduction. The compressed data now
fit within the earlier 10,521,018-byte headroom in size alone.
A Lean encoding, its decoding proof and kernel timings remain open.

## Modeled transcript cost

Retain 96/46/19 blocks, 14/16/16 columns, 4/4/4 folding and
14/11/9 draws. The original L0 live counts 6/7/8/9 give a mandatory
search tail of 1.2114% rounded up at 28.3 million trials. Use 7/8/9/9
on L0 and leave the other layers unchanged. This adds 48 fixed bytes.
Move one nonce bit from field 10 to field 14 within the same suffix
and limit optional windows to 15/15/25. The aggregate search risk
bound is 0.98921% rounded up, close to the 1% budget. Nonce exhaustion
is below 2.14 · 10⁻²².

The two 200,000-stream holdouts give means of 34,530.79 and 34,531.28
bytes. Their combined mean is **34,531.03 bytes**, about 196 bytes
above the previous simplified proof and 370 above the 34,161.12-byte
search reference. Neither holdout contained a sub-32-KiB proof.
This is a paper model. Verifier and secure-step timings have not been
measured for these parameters.

For a proof that skips intermediate slots, see the
[direct block calculation and measured join cost](RadiusJump.md).
It keeps the same witnesses and changes only the endpoint bounds.

## Lean cost of a single endpoint power

Run `python radius_kernel.py` from the development shell. Each file
checks 24 different upper bounds for powers of miss probabilities
using `decide +kernel`. The table gives the median of three local
Lean 4.36 type-checking times divided by 24, in milliseconds.
The exact method rounds up once after integer exponentiation.
The other two round up after each multiplication at scale 10¹³.

| Exponent | Linear recurrence | Exact power | Repeated squaring |
|---|---:|---:|---:|
| 2,200 | 13.29 | 1.57 | 0.63 |
| 6,250 | 27.42 | 2.61 | 1.35 |

For one upper power at each end of 796 and 780 distinct intervals,
respectively, this projects to about 64 seconds with linear recurrence
and 3 seconds with repeated squaring. This comparison assumes a single
terminal index per interval. In the main proof the intervening slots
still supply the group sums. The [auxiliary argument](RadiusBlocks.md)
can skip them because it needs only the block boundaries.

The benchmark excludes decoding, tail sums, clipping, sign checks
and integration with the existing certificate. It measures Lean type
checking locally. The competition's 600-second kernel limit applies
to the whole certificate. Feasibility still depends on reducing or
sharing the 10.4 million main group evaluations and timing the full
checker in the harness.

## Two secants replace the main branch search

Use the [group notation](RadiusGroups.md#1-reduce-a-group-to-three-sums)
at one endpoint. Write Xᵢ = Hᵢ−A and Yᵢ = B−Lᵢ. For **any** c ≥ 0,

    max(0,Xᵢ,Yᵢ)² ≤ max(c,Xᵢ)² + max(c,Yᵢ)² − c².

Indeed the larger square dominates the left side and the smaller
is at least c². Choose c = max(0,(B−A)/2), rounded down in the
integer calculation. This is the common height of the two affine
branches where they meet when Hᵢ = Lᵢ and B ≥ A. No assumption
on their meeting point or the sign of B−A enters the inequality.

For either sequence W of length r with entries in [x,y], set
p = max(c,x) and q = max(c,y). By convexity of max(c,w)²,

    Σ max(c,Wᵢ)² ≤ r p² + (q−p)(q+p)(Σ Wᵢ−rx)/(y−x).

For p = q take just the first term, including when x = y.
To prove the inequality algebraically, write each Wᵢ as a convex
combination of x and y. The corresponding combination of p and q
dominates both c and Wᵢ. Now square and use the square identity
in the [endpoint lemma](RadiusChords.md#the-endpoint-lemma).
Sum and round each quotient upward. Use the same downward variation
bounds as [before](RadiusGroups.md#2-sum-the-squared-maximum) to
enclose the two sequences.

This removes the four prefixes of squares and the recursive search
for which branch wins. The remaining 14 prefixes are the two tail
bounds, variance and two variations for each threshold, plus the
four price sums. The argument works on any subdivision of a group.
In the L0 log band with boundary indices 8 and 10 use two halves
for groups of length at least two. Everywhere else use a single
piece. This is a choice of witness. The same inequality applies
throughout, and no clipping parameter changes at a midpoint.

    python radius_slots.py --core --sparse --secant-groups --check-groups
    python radius_slots.py --rungs --sparse --secant-groups --check-groups

Here the secant bound drives acceptance. The extra check sums the
individual squared radii to test the bound directly for nonzero
groups. The original grouped replay remains available for comparison.

| Main check | Branch search | Two secants |
|---|---:|---:|
| Prefix fields | 18 | 14 |
| Recursive branch splits | 444,387 | 0 |
| L0 accepted intervals | 12,835 | 12,879 |
| L1 accepted intervals | 9,794 | 9,843 |
| Distinct intervals per layer, summed | 1,576 | 1,656 |
| Group evaluations | 10,421,312 | 10,489,218 |

The two secants add 93 accepted intervals and about 0.65% more group
evaluations. The simpler proof still needs the affine tail recurrence
and two integer divisions per nonconstant pair of secants. No kernel
speedup follows from the smaller number of prefix fields alone.

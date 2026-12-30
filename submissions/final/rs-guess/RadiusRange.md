# A uniform history bound

The measurements below use the earlier fee and search grid. The
[current replay and costs](RadiusPipeline.md#from-cells-to-endpoint-signs)
use the exact seven-bit fee and the rational tilt in the grid search.

This variant of the [coarse proof](RadiusCoarse.md) keeps the same
trees and trial data. It changes only the bound for history variance.
The new frequency cover is obtained by replay. Agreement, list sizes,
the exceptional probability and the modeled transcript stay unchanged.

## One constant for both endpoints

Write [l,h] for the frequency cell and a+1,…,b for the predecessor
indices in the group. For either tail uᵢ, bound the sum of the history
charges by a constant times the sum of the tails. The constants are

    one hit     h (1−l)^a
    two hits    h (1−l)^(s−2) (1+(s−1)h),     s = max(2,a+1).

Use zero for the second constant if b < 2. Powers with exponent zero
are one, including at the boundary.

Indeed, at frequency y < 1 put x = 1−y. The charge is
uᵢ(1−uᵢ)y/x. For the one-hit tail, (1−uᵢ)/x = x^(i−1).
For two hits the first index has zero tail. From index two onward,
(1−uᵢ)/x = x^(i−2)(1+(i−1)y). The deficit 1−uᵢ decreases with i
because one more draw cannot undo a hit. It suffices to bound the
factor at the first relevant index. Substitute x ≤ 1−l and y ≤ h
in each nonnegative factor. At y = 1 the prescribed charge is zero.

Consequently, if D₀,D₁ are the two directed upper sums already
computed for the group, multiplying both by the same constant gives
an affine upper bound throughout the cell. This uses only monotonicity
and distributivity. In particular it removes the products of affine
lines in the [earlier history calculation](RadiusJump.md#history-variance)
and the need to look up the opposite endpoint's sum for this term.

Keep the upper miss power in units of 10⁻¹¹. Round up after multiplying
by h, again after multiplying by 1+(s−1)h when applicable, and after
multiplying by each upper sum in 10⁻⁷ units. The resulting integer
bounds can be used directly in the existing variance debit.

## Why keep the mean in the spread bound?

A simpler candidate for the spread of r perturbed tails in [X,Y] is
r(Y−X)²/4, by centering at the midpoint. With the uniform history
bound this failed the L0 witness at leaf counter 83, band endpoint
10 and frequency cell [173225670,173225671] / 10¹⁰. The retained
bound (rY−B)(D−rX)/r uses the sum bounds B,D already computed for
the mean. It needs one product and one division and passes both layers.

## Replay and Lean cost

    taskset -c 3 python radius_slots.py --core --range-lean --batch
    taskset -c 3 python radius_slots.py --rungs --range-lean --batch
    python -m unittest test_radius_jump

Use just --simple-history with the layer flag for the scalar replay.
The [interval code](radius_groups.hpp) also runs against exact rational
binomial sums in the tests. The packed audit checks the score at every
accepted endpoint. The [Lean sample](radius_range_kernel.py) checks an
earlier step, from supplied block coordinates to the score inputs.

| Layer | Leaves | Trials | Accepted cells across leaves | Distinct cells | Range and cell pairs | Packed squares |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 180 | 323 | 15,533 | 866 | 90,775 | 141,697 |
| L1 | 121 | 269 | 11,637 | 951 | 111,888 | 169,783 |

Relative to the original coarse proof the number of accepted cells
rises from 26,176 to 27,170 and distinct range and cell pairs from
183,749 to 202,663. The latter count assumes reuse across leaves.

The [sampler](radius_range_sample.hpp) walks the distinct pairs in
lexicographic order, taking 192 per layer at a fixed stride. Each
check evaluates the two curvature errors, two history constants,
directed block products, weighted index, tail sums, means and both
variance charges at both ends. It compares all 22 outputs packed
in 64-bit fields with the integer implementation. The shifted means
use bias 2³² and the other signed outputs use 2⁶². As in the
[score benchmark](RadiusBatch.md), the Lean proof by kernel reduction
is for the sampled calculation alone.

| Layer | Control (ms) | 96 pairs (ms) | 192 pairs (ms) | Projected seconds |
|---|---:|---:|---:|---:|
| L0 | 2.11 | 89.0 | 137.0 | 64–82 |
| L1 | 2.21 | 79.3 | 145.0 | 83–90 |

These are medians of three local type checks. Subtract the control,
divide by sample size and multiply by the distinct range and cell
count. The two sample sizes give about 147–172 seconds together.
The earlier run on the same samples gave 141–152 seconds. This is
a timing estimate for arithmetic on supplied inputs. It excludes
deriving the blocks, loading and sharing data, other proof terms
and the rest of the certificate. Two historical local certificates
for different entry versions took 430 and 485 seconds of the 600
second comparator budget. These measurements provide no reliable
margin for a scalar implementation.

## Where the repeated work is

Before adding interpolation errors, all block products depend only
on the predecessor range and the endpoint frequency. The two
endpoints of each pair give 405,326 requests, but only 59,763
distinct range and frequency pairs in L0 and 67,596 in L1.
The weighted index, sum deficits and first and last deficits can
therefore be computed once for each of 127,359 pairs. The curvature,
history rate and spread still depend on the cell.

Alternatively, group cells by predecessor range before applying
the [packed products](RadiusBatch.md#deriving-the-block-inputs).
This keeps the range length and all divisions by that length common.
Across 334 L0 ranges and 283 L1 ranges the replay requires 5,807
and 7,112 batches of 16 cells respectively, including padding.

## Packed range calculation

Use the [packed product and exact division](RadiusBatch.md#deriving-the-block-inputs)
with 16 lanes and 224 bits per digit. A packet holds cells with
the same predecessor indices a+1,…,b. The left and right frequency
endpoints are separate columns. The only division by a quantity
that varies across cells is in the cap on curvature. Compute the cap
once per cell before packing. Every other denominator is constant
across the packet, including r = b−a.

Here are the bounds needed for a direct integer proof. Write U = 10¹¹,
Y = 10¹⁰, P = 10⁷. In this section l,h are in grid units of 1/Y.
Put Δ = h−l. Cancel U in the [curvature bound](RadiusJump.md#one-error-per-block)
before multiplying, so

    g = ⌈Δ² b(b−1) / (8 · 10⁹)⌉.

For l > 0 use the cap ⌈Δ² U/(4l²)⌉. For l = 0 supply 2⁶².
At zero the left miss powers are exactly U, hence the two-hit
error before capping is g and the three-hit error already takes
the minimum with g. Since g < 2⁵⁹ the sentinel has no effect.

Both errors are at most U. For h ≤ 2l this follows from the cap.
Otherwise the cover requires h ≤ Y/T where b ≤ T. Thus g ≤ ⌈U/8⌉,
and even a rounded miss power is below 2U. The cap itself fits
in 2⁶² for the nonzero cells of the replay, checked on input.
For nonnegative x,y < 2⁸⁰ use x−(x−y)⁺ for the minimum, using
the [guard bit](RadiusBatch.md#compute-the-residuals-over-naturals)
at bit 80.

For a division by q write n for the numerator **including** the
rounding bias, if any. The two conditions for exact division are
nq < 2¹⁴⁴ and n/q < 2⁸⁰. The following loose bounds also allow
products of inputs from different lanes before diagonal extraction.

* The block norm bounds give first and last deficits below 2U,
  sum deficits below 2rU and indexed product operands below
  2U and 2r²U. Products before division by U are below 2¹⁰¹.
* For curvature, the largest intermediate before division by
  3Y is bounded by 2⁶⁰ · 6250 · Y + 3Y < 2¹⁰⁶.
  The preceding products with a miss power are below 2⁹⁷.
* In tail units each lower sum is at least −2rP and each upper
  sum at most 4rP. The first and last deficit bounds and the two
  errors therefore put both nonnegative spread factors below
  8rP < 2³⁹. Their product plus r−1 fits in 79 bits.
* The history rate is below 2U · 6251. Its product with the
  upper sum is below 2⁸⁹. After division by U the remaining
  multiplication by at most 71P gives a numerator below 2⁸³
  for division by 500.
* The weighted index uses bias 2⁶² · 10⁴ before division by 10⁴.
  The debit 3g₃r(r−1)/2 is smaller than the bias. The two
  nonnegative products contributing to the raw index each give
  less than 2⁶⁵ after division by U. For the means, shifting
  the two sums by r · 2³² makes both nonnegative and below 2⁴⁶.

All constants are shared within a packet. The arithmetic requires
no signed division. The Lean proofs for
[reciprocal division](RadiusReciprocal.lean) and [digit positions](RadiusPositions.lean)
are independent of the application and use only Lean core.

## Measurements

    lean -j1 RadiusPositions.lean
    lean -j1 RadiusReciprocal.lean
    taskset -c 3 python radius_slots.py --core --range-batch --batch
    taskset -c 3 python radius_slots.py --rungs --range-batch --batch

The [replay](radius_range_batch.py) checked all 22 outputs per
range and cell pair against the scalar implementation. The generated
Lean checks compare the packed output columns for 16 evenly spaced
batches per layer. Local median kernel times in milliseconds were

| Layer | Control | 8 batches | 16 batches | All batches, projected |
|---|---:|---:|---:|---:|
| L0 | 2.25 | 19.9 | 35.9 | 12.2–12.8 s |
| L1 | 2.33 | 19.6 | 37.8 | 15.4–15.8 s |

Together that gives **28–29 seconds** for the same arithmetic as
the 147–172 second scalar estimate, with the squared cell width and
curvature cap supplied. It excludes generating and moving the input
columns. The two 16-batch samples alone use about 4 MB of Lean source
with literal inputs and reference answers. A competition certificate
would have to derive columns and feed them directly to the score.

## Reusing columns in the score

    python radius_slots.py --core --shared-range
    python radius_slots.py --rungs --shared-range

A single ordering avoids extracting and repacking every range
column for every leaf. Partition all frequency cells into packets
of at most 16. For each packet compute the union of the predecessor
ranges needed by its cells. Each range is evaluated once for both
ends. Every leaf meeting the packet then consumes these columns
directly, once at each end. Use its linear coefficient sign to select
the lower or upper sum. The two mean bounds already have the required
translation. Add the common bias 2⁶² to the variance column.

If a range is unused by a cell, fill that lane from any cell in
the packet using the range. If a leaf omits a cell, its constraint
values there may be zero. All lanes must still obey the input size
bounds, which the replay checks. At the final sign check only require
the bits of lanes belonging to the leaf. The no-carry proof includes
every mixed term, so an arbitrary score in an unused lane cannot
affect a required bit. The per-leaf covers are unchanged.

Packet choice is free. The replay starts each packet with the remaining
cell having the largest sum of square counts over its leaves. It adds
the 15 cells closest in requested work, charging 21 per differing range
and the leaf's square count per differing leaf. This heuristic reflects
about 2.1 ms per range and two endpoint calls of about 50 µs per square.
Only the resulting order and coverage matter to the proof.

| Layer | Packets | Range batches | Endpoint score batches | Packed squares | Active scores matched |
|---|---:|---:|---:|---:|---:|
| L0 | 55 | 7,902 | 7,294 | 450,764 | 31,066 |
| L1 | 60 | 9,858 | 5,502 | 551,758 | 23,274 |

The joint replay matched all 54,340 signed scalar scores exactly.
This layout trades more arithmetic for direct reuse. At the measured
rates the 17,760 range batches cost roughly 37–40 seconds and the
1,002,522 packed squares about 45–51 seconds. The estimate excludes
block generation, the affine sum, lookup, witness decoding, residual
proofs and the existing certificate. The independent arrangement
costs roughly 42–45 seconds for these same two components before
moving columns. The shared arrangement is worthwhile if moving
columns costs more than the extra arithmetic. Neither projection
establishes compliance with the 600-second comparator cap.

The [single-order replay](RadiusPipeline.md) now also derives the
block and constraint columns within each packet. It avoids per-range
fill choices by computing every requested range in every lane.

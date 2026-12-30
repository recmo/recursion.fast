# A single cell order for the main proof

Use the [coarse witnesses](RadiusCoarse.md) with the
[uniform history bound](RadiusRange.md). The input to the local
inequalities consists of the trial trees, the cell boundaries and
which leaves use each cell. The block, range and constraint tables
can all be derived in that order. No table of intermediate values
needs to be trusted or included in the submission.

## Cover every leaf at once

The trial tree partitions possible laws. A separate tree partitions
the frequency interval by repeated midpoint splits on the integer
grid from 0 to 10¹⁰. Number the trial leaves from left to right
across bands. At each frequency node place a natural number M whose
bit i requests the local endpoint checks for trial leaf i on that
whole interval. Missing bits impose no local condition. Each leaf
can therefore stop at a different depth in the same frequency tree.

At a terminal frequency node return M. At a split with return values
A and B from the two children return

    M OR (A AND B).

Require the root to return 2ᴺ−1 for N trial leaves. To prove this
works let P(l,h,i) be any assertion closed under joining adjacent
intervals. Induct on the frequency tree. A set bit either has a
local proof or is present in both children. In the latter case the
two conclusions join at the midpoint. The desired assertion for
the application is positivity of the leaf bound at every frequency
in the closed interval. Both children contain their common endpoint.

[RadiusCover.lean](RadiusCover.lean) proves this implication for
arbitrary P in Lean core. The [generator](radius_cover.py) uses the
exact midpoint splits of the replay and checks the full root equality
by kernel reduction. Overlap is harmless. There is no per-leaf search
or disjointness theorem in this argument.

| Layer | Leaves | Nodes including empty masks | Tree definition bytes | Median type checking |
|---|---:|---:|---:|---:|
| L0 | 180 | 851 | 35,600 | 33.2 ms |
| L1 | 121 | 671 | 22,284 | 32.2 ms |

These timings include the abstract lemma and the root equality.
The premise about the local inequalities still needs a Lean proof.

## From cells to endpoint signs

Use [one ordering](RadiusRange.md#reusing-columns-in-the-score) for
all calculations. Supply a permutation of the nonempty nodes, in
packets of 16. The permutation is an optimization. Its validation
must ensure that all requested bits are checked. Fill a short packet
by repeating its last cell and ignore the extra lanes at the sign test.

1. For each end, generate the [block pairs](RadiusJump.md) for all
   requested lengths by halving. Cache the power H separately from
   the sum S and indexed sum W. To join lengths j and k for S and W
   one needs Hⱼ, Sⱼ, Wⱼ, Sₖ and Wₖ. This avoids computing Hⱼ₊ₖ unless
   it too is requested. Use one [binary lower bound](RadiusBinaryBlocks.md)
   and a uniform error allowance for both coordinates.
2. For each range used anywhere in the packet, compute its columns
   in **every** lane. The two endpoints retain their positions. The
   rule for admissible cell width uses the maximum layer length T,
   so it is valid for any shorter range, including those unused at
   that cell. Check the column size bounds in every lane.
3. Compute each positive cut index once per packet. Its two-hit
   probability is one minus the sum of the two coordinates of H.
   Subtract the lower curvature allowance or add the upper one
   before rounding outwards. For the upper tail bound start at two
   units instead of one and subtract the extra unit after rounding. This keeps the numerator nonnegative. The other six
   cell quantities per endpoint are support, frequency, two log
   bounds and two [rational tilt bounds](RadiusRationalTilt.md). They are common to all leaves.
4. For each requested leaf, select the appropriate signed columns
   and apply the [sign test](RadiusBatch.md). Require both signs
   at every lane requesting that leaf. The no-carry bound still
   applies in unused lanes. No range column changes lane positions.

The [independent replay](radius_pipeline.py) derives these inputs
from the cell coordinates and the prepared leaf coefficients. In
binary mode it unpacks the columns and recomputes each active score
with scalar arithmetic. On stops shared with the initial cover,
the first three inputs agree with the
search. The fourth is larger by exactly ten integer units
because [the log band no longer needs a debit](RadiusBand.md).

The new search uses the seven-bit fee on each of t−1 rounds and
omits the old count penalty. The older exponential search admitted
an L0 cell that failed binary replay under this fee. The search now
uses the same rational tilt as the proof. Starting at scale 10¹⁷,
[the interval kernel](radius_chords.hpp) uses twelve directed
squarings to bound the power. The replay independently computes
the exact 4096th power, and checks both signs for every active cell.
All 55,754 scores passed after [reusing smaller cells](#reuse-both-halves-of-a-cell). The [fraction tests](test_radius_binary_blocks.py)
check the underlying bounds separately.

| Layer | Cells | Packets | Power joins | Sum and indexed joins | Cuts across packets | Scores matched |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 829 | 52 | 36,068 | 8,304 | 2,935 | 32,998 |
| L1 | 655 | 41 | 39,264 | 9,976 | 1,865 | 22,756 |

Using the [binary timings](RadiusBinaryBlocks.md#cost-and-replay),
charge 75,332 power joins and the incremental cost of 18,280 full
joins. This projects to 7.6–8.8 seconds. The 14,228 range batches
add 22.8–24.5 seconds including decimal conversion. The
[correction word benchmark](RadiusBatch.md#cost-of-the-correction-words)
gives 69–81 µs per packed square. Scaling to 702,136 squares
gives 48.7–56.9 seconds. The partial estimate is **79.0–90.2
seconds**. The earlier 61.9–69.1 second projection used specialized
formulas with indices and coefficients already expanded.
A separate [diagnostic](radius_tilt_kernel.py) compares all six pairs
against Python on every cell. The 17,808 signed outputs use groups
of 32 cells to reduce the number of declarations.
These partial kernel estimates omit general join overhead, lookup,
cuts, affine terms, checking trial coefficients, the auxiliary proof
and the existing submission.

### Reuse after swapping cells

For the binary calculation start from the [nearest-cell order](RadiusRange.md#reusing-columns-in-the-score).
A packet pays for each requested range and for each leaf meeting any
of its cells. Use the same weights as in that initial order, 21 for
a range and the square count for a leaf.

Consider swapping cell i in packet A with cell j in packet B. Let
N(i) be the features of i, R(B) the union in B, and U(i) the
features needed only by i within A. In the direction from A to B,
charge the weight of N(i) outside R(B), and refund the weight of
U(i) outside N(j). Add the reverse direction to obtain the exact
change in the two union costs. Indeed the only features that can
disappear from A belong to U(i), and a feature also required by j
remains present. The same description covers an empty lane.

The [order generator](radius_range_batch.py) applies improving
exchanges on disjoint packet pairs until none remains. Each step
decreases a nonnegative integer. This search is outside the proof.
The witness still specifies one ordering of the same cells. All
required signs are checked with their new neighbors, including the
bounds on unused lanes.

| Layer | Range batches before → after | Endpoint batches before → after | Packed squares before → after |
|---|---:|---:|---:|
| L0 | 7,473 → 7,171 | 7,234 → 6,164 | 447,046 → 384,492 |
| L1 | 7,765 → 7,389 | 4,756 → 4,064 | 465,776 → 404,154 |

The two saved cell lists were byte-identical to their inputs before
the exchanges. The reduction of 124,176 squares changes only the
evaluation order and the amount of work done in unused lanes.

### Reuse both halves of a cell

A packet computes a score for every lane when even one lane needs
that leaf. After the exchanges, some of these unused lanes already
contain the two halves of a cell checked elsewhere. A leaf may drop
a packet when its original cover can still be obtained by midpoint
subdivision in the remaining packets.

For a fixed leaf let A be its retained packets. Starting at each of
its original cells, stop at the first cell present in A. Otherwise
require both children recursively. A unit cell cannot split. This
is the same union and intersection rule as the [cover proof](RadiusCover.lean).
The search tries dropping packets with few requested lanes first.
It rechecks **every** original cell after each deletion, since an
earlier deletion may depend on the packet now being removed.

Only the final stops appear in the proof. Rebuild the masks there
and require a fresh positive sign at **both** ends of each stop.
The original cell and its children use different directed errors.
No monotonicity of the rounded bounds is assumed. The search
does not change the law partition, trial coefficients or agreement.
Every stop uses an existing lane, so all arithmetic on a retained
packet can reuse its original range columns.

| Layer | Retained range batches | Endpoint batches | Packed squares | Newly requested endpoints |
|---|---:|---:|---:|---:|
| L0 | 7,039 | 5,358 | 340,186 | 3,950 |
| L1 | 7,189 | 3,524 | 361,950 | 2,536 |

The two cell lists remain byte-identical. There are 3,530 more
active endpoint scores, but 1,346 fewer endpoint batches and
86,510 fewer packed squares. The [cover generator](radius_cover.py)
uses the original number of requested lanes to order deletions,
breaking ties by packet number. It retains the original packet
assignments. The final masks cost 690 extra bytes.

## Main witness size and checks

The [witness generator](radius_witness.py) emits one definition per
trial. All 301 leaves, 592 trials and 11,693 groups are present.
A group has three natural numbers and a reference to a shortening
route. The first number packs counts, masses, prices and the slope.
Each of the other two packs a signed shape offset by 256, a center,
two correction counts and the corrections in order. The generator
rejects overflowing fields. An [independent decoder](test_radius_witness.py)
reproduces all 23,386 slots in the two original group files.

Keep the two slot words opaque to the trial and mass checks.
[RadiusSlotWord.lean](RadiusSlotWord.lean) decodes them where
the corrections enter the sign test. A 20-bit center and three-bit
counts followed by 4-bit indices and 23-bit weights give the
[arm bounds](RadiusBatch.md#compute-the-residuals-over-naturals)
for every possible word. Extend the constraint vector by zero
for missing indices. In the numerical inputs, all indices already
refer to existing constraints. The proof needs only the bounds
and nonpositive means of the indexed constraints actually used.

The proof does not depend on the encoder being correct. Kernel
reduction checks the counts and the following structural conditions.

* The dual vector length agrees with the path depth. Split indices
  and thresholds are within their upper bounds.
* Trial weights are positive. Length and width are in range.
  Group lengths are positive and total t−1.
* The pair masses are positive and the sum weighted by predecessor
  index is strictly between zero and 10¹⁵. The late mass is positive
  and below 10⁸.

In addition, Lean recomputes the empty mass and proves that all
46,772 [group logarithm prices](RadiusPrices.md) pass the directed
integer checks. It also checks 1,776 trial prices, 592 tilt bounds
and the [shortening endpoints](RadiusShorten.md) for all 11,693
groups. The table proof is included in each standalone test.
The generated theorem `all_good` then proves the exact product
bound at **every** excess count in the layer for each group, along
with the tilt and slope bounds. Both layers report only the standard
Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

The [shared build](radius_local.py) compiles the generic algebra
once and imports both witness modules into the same environment.
[RadiusCounts.lean](RadiusCounts.lean) interprets the factorial
ratios as subset counts. The [path proof](RadiusShorten.md#counting-paths)
counts the assignments and mask draws that preserve the kernel.
The [final module](RadiusLocal.lean.in) proves `all_path` and
`all_slot` for each layer. The latter supplies both the upper and
lower bounds for the same sampling procedure at every group.

The [trial proof](RadiusExposure.md#from-slots-to-a-trial) composes
these bounds for an arbitrary valid schedule. The [trace construction](RadiusAssemble.lean)
uses just retained marks and the numerical slot costs. The
[prefix potential](RadiusPrefix.lean) discharges those costs under
the directed price inequalities. [RadiusExperiment.lean](RadiusExperiment.lean)
then proves the union bound and the mean score bound for independent
draws outside the union.
The [midpoint proof](RadiusMidpoint.lean) establishes self-consistency
of the label law given the midpoint comparison. All these theorems
report only the three standard axioms above.

[Maximum.moments](RadiusMaximum.lean) starts at a local maximum
on the normalized simplex with its product identities and hit law.
It proves the mean and history variance bound for arbitrary
thresholds via the [quadratic comparison](RadiusQuadratic.lean)
and the [one-step potential](RadiusHistory.lean).

[RadiusPeak.lean](RadiusPeak.lean) supplies the maximizing law.
For auxiliary rows [RadiusCaps.lean](RadiusCaps.lean) requires
the size, overlap and numerical bounds of the row. For the main
rows [RadiusLayer.lean](RadiusLayer.lean) assumes the list and site
counts, mark counts and overlap bounds. It checks the atom bound
and both collision estimates for the same law. The low-regime collision
estimate is conditional on the specified cut on the tilted site mean.
[RadiusTiltFloor.lean](RadiusTiltFloor.lean) checks the tilt bounds
through the integer power ratio and rounded tangent correction.
[RadiusTiltScore.lean](RadiusTiltScore.lean) proves that the four
signed scores computed by integer division bound the tilt on any
cell. [RadiusBandCell.lean](RadiusBandCell.lean) handles the signed
logarithms and [RadiusSite.lean](RadiusSite.lean) the reciprocal and
frequency constraints. The six common pairs are now proved for every
cell, including the first one.

The [band selection proof](RadiusBand.md#select-one-actual-leaf)
checks the actual witness trees. Given the list, mark and site
hypotheses, it reaches a leaf with a single collision denominator
and proves that every signed constraint has nonpositive mean.
[RadiusProtocols.lean.in](RadiusProtocols.lean.in) now builds the
experiment catalog directly from the decoded trees. Its `rare` theorems
bound the union for L0 by 323 · 2⁻²⁸⁰ and for L1 by 269 · 2⁻²⁸⁰.
These two probability bounds use only the field size. They allow any
table and polynomial family after the draw.

For the conditional `list_bound`, assume distinct polynomials,
common evaluations on the marks, injectivity on their union, the
given site and mark counts, a draw outside this union of trial events,
and the auxiliary list bounds. Scalar separation and interpolation
then give the overlap condition. For each trial at the selected leaf,
[RadiusIncome.lean](RadiusIncome.lean) bounds its normalized mean by
zero under precisely the selected collision denominator. The remaining
premise `Positive` is [one strict inequality](RadiusPrices.md#one-inequality-at-the-selected-leaf)
for the combined weighted mean. No separate trial functions or
nonpositivity proofs need to be supplied by the cell checker.

The [clipping tables](radius_chord.py) cover the normalized
conditional mean from zero to one. The kernel checks 24,975 chord
comparisons and [certifies the endpoints](RadiusChecks.md#main-rows)
for all 135 chords. [RadiusEnvelope.lean](RadiusEnvelope.lean)
extends these tests to every interior point. Given a maximizing law
on the simplex, [RadiusIndicator.lean](RadiusIndicator.lean) proves
the conditional variance and exponential moment inequalities.
The generated theorems `layer0` and `layer1` combine them with
the tables. Each proves the conditional bound for every slot shape,
including the linear and second-moment options. The generator scales
the abscissa by 2²⁰ and the ordinate by 10⁷ · 2⁴⁰ after adding six.
The theorem undoes both changes of coordinates.

The two `history` theorems then apply this bound for any number of
independent draws at either threshold. [RadiusLayerHistory.lean](RadiusLayerHistory.lean)
applies both tables to the laws constructed above and checks the
site mean and inverse-frequency bounds. [RadiusGroup.lean](RadiusGroup.lean)
combines the resulting inequalities for a group given its mean
identity and two corrections of nonpositive mean. The remaining
work includes linking those exact polynomials to the integer
coefficient collection and proving the signs on the frequency cells.
The 135 clipping intervals and 55,754 frequency endpoint scores
answer different questions.

[RadiusDeletion.lean](RadiusDeletion.lean) proves the [threshold
identity](RadiusDeletion.md) for arbitrary deletions. [RadiusRepeat.lean](RadiusRepeat.lean)
charges repeated labels to equal pairs of independent draws.
[RadiusReward.lean](RadiusReward.lean) expresses the exact mean
payment using the same two history thresholds. Its `nonpositive`
theorem requires the retained score cap, price and collision bounds,
and a lower estimate of the expected payments. [RadiusPriced.lean](RadiusPriced.lean)
derives this lower estimate for one group and threshold from the
clipping table, the group mean identity and signed corrections. It
keeps arbitrary signed slopes and requires one shared nonnegative
clipping price.

[RadiusEndpointSign.lean](RadiusEndpointSign.lean) connects a
successful natural-number mask check to the inequality at any
requested lane. It uses two nonnegative dot products for the
affine sum, and obtains both correction arms directly from the
slot words. Its inputs still require the translated range bounds
and coefficient limits. The table of active scores above records
Python checks of their values. The general theorem and the Lean
cover checks alone do not prove these local numerical premises.

[RadiusMass.lean](RadiusMass.lean) proves that the group accumulator
gives exactly the normalized empty mass. [RadiusLogPrice.lean](RadiusLogPrice.lean)
derives real logarithm bounds from integer comparisons and proves
the local price inequalities for rounded coefficients.
[RadiusBids.lean](RadiusBids.lean) checks only the first and last
pair prices of each group. [RadiusDebit.lean](RadiusDebit.lean)
proves that the unsigned suffix calculation implies the signed
price inequalities. [RadiusSuffix.lean](RadiusSuffix.lean)
proves that every interior price satisfies the deletion bound,
and [RadiusDesign.lean](RadiusDesign.lean) combines the grouped
prices, mass and slot inequalities into a protocol. The cap data
add three signed integers per trial. All prices are derived from
the checked data in both layers.

The [two-block theorem](RadiusAuxBlocks.lean) covers any auxiliary
trial satisfying the bracket conditions. [RadiusAuxInteger.lean](RadiusAuxInteger.lean)
reduces all the secant price checks to the [three shared tables](RadiusBlocks.md#integer-witnesses-without-a-square-root-per-endpoint).
[RadiusAuxWeights.lean](RadiusAuxWeights.lean) collects the shared
terms. [RadiusAuxSign.lean](RadiusAuxSign.lean) proves positivity
from two endpoint bounds on cells with positive lower frequency.
[RadiusAuxOrigin.lean](RadiusAuxOrigin.lean) extends this to all
intervals. [RadiusAuxMean.lean](RadiusAuxMean.lean) extracts a
positive trial and transfers its mean to the clipped rewards.
[RadiusAuxCover.lean](RadiusAuxCover.lean) uses one coverage identity
for all 503 crossings. [RadiusAuxRanges.lean](RadiusAuxRanges.lean)
reduces slot coverage to the local endpoint checks.
[RadiusAuxLines.lean](RadiusAuxLines.lean) constructs both lines
from the table and proves their ranges. [RadiusAuxRounded.lean](RadiusAuxRounded.lean)
bounds the trial terms and both hit constraints using the five
rounded endpoint columns. The `of_scores` theorem now takes signs
of these expressions with real coefficients and support terms.
[RadiusAuxCash.lean](RadiusAuxCash.lean) bounds the signed constant
and support division. [RadiusAuxCell.lean](RadiusAuxCell.lean)
derives the debit lines and verifies that the integer score checks
imply all local conditions, given the trial lengths, prices, fees
and table. These implications concern the earlier 503 crossings.
The [pair chord](RadiusPairChord.md) uses 326 crossings and a
different score. Its [new checker](RadiusPairCheck.lean) checks every
sign and interval from the given prices. The [point bounds](RadiusPairPoint.lean)
include both endpoint powers and scaled prefixes. It remains to prove
the signed corrections and assembly for this checker, derive the
prices and fees, and connect the results to each experiment and the
earlier rows.

The remaining steps also include instantiating the main cell inequalities,
checking the coefficient choices and positive endpoint scores,
and linking the result to the submission. Neither the 1,200-second
build cap nor the 600-second comparator cap has been verified for
the combined entry.

## Kernel replay and the competition budget

### Combined research build

A clean [local build](radius_local.py) with prebuilt Mathlib
checked 147 research modules and three throughput diagnostics.
The 147 modules passed the [source rule](../../../scripts/source-rule.py).
The sum of their sequential Lean calls was 243.60 seconds.
The full 338.42 seconds of wall time included Python generation,
the diagnostic builds, kernel replay and an 8.63-second comparison
of the six common column pairs after replay.

[RadiusReplay.lean](RadiusReplay.lean) imports the shared external
dependencies once and submits the declarations in build order.
The 150 modules took 51.684 seconds. Subtract the three diagnostic
modules (0.434 seconds) before adding the projected arithmetic.

| Component | Kernel replay |
|---|---:|
| Main tree witnesses, both layers | 15.799 s |
| Pair chord comparisons on all cells, given prices | 27.245 s |
| Clipping chord tables | 3.490 s |
| Other research declarations and replay overhead | 4.716 s |
| **Total excluding diagnostics** | **51.250 s** |

The two witnesses took 22.78 and 16.34 seconds to compile. Their
kernel replay fell from 34.233 to 22.543 seconds with direct folds,
then to 15.799 seconds with the [slot word bounds](RadiusSlotWord.lean).
The packed sign proof through [RadiusEndpointSign](RadiusEndpointSign.lean)
is included, as are earlier auxiliary lemmas for comparison.

The common source totals 3,491,029 bytes. The pair chord modules
add 378,952 bytes. With the two main cover definitions (57,884
bytes) and the existing submission (23,033,414 bytes), the
[season limit](../../../harness/season.toml) leaves 6,593,153 bytes.
This counts the new and old proofs together and omits remaining
generic proofs, packet order and integration.

Adding the [main arithmetic estimate](#from-cells-to-endpoint-signs)
gives 130.3–141.4 seconds. The archived production modules
PackedBandLayer0 and PackedBandLayer1 took 2.157 and 3.939 seconds
to replay. Their sources match this checkout. If integration
displaces both, subtracting just those checks gives **124.2–135.4
seconds** of additional replay. Keep L2 and the shared lemmas in
the budget.

Two older local certificates for different entries left 115.4
and 170 seconds of comparator time. The projection exceeds the
first margin, and the second leaves about 35–46 seconds for
exports, general join and lookup costs, cuts, affine terms,
coefficient checks, missing proofs and integration. The comparator
checks the reachable declarations of the whole entry. Only an
integrated run can establish a fit.

### Cost of deriving the columns

The older 25,360-cell auxiliary proof checked supplied columns in
16.87 seconds, but its diagnostic input alone took 24,940,404 bytes.
Deriving the columns from repriced offers on a 133-cell sample
took 2.00 seconds, projecting to 381 seconds for that proof.
The [pair chord](RadiusPairChord.md) and [two-division power check](RadiusPowerBlock.md)
replaced it. The current combined build includes the 11 modules
deriving all local comparisons for the 15,834 cells of this
smaller cover. They still assume the supplied trial prices.

The [wide group variant](RadiusWide.md) spends more agreement to
reduce this cost. The figures above use the coarse witnesses.

## Reproduce

From this directory run the following in the development shell with
the search dependencies available. The two layer commands check the
coverage identities in Lean and compare all derived endpoint scores
against the scalar calculation in Python. The last command builds and
checks the shared modules in a temporary directory. Its argument
is a Lake checkout with the same manifest and built Mathlib.
Use `--binary-blocks` in place of `--prune-cover` for the original
cover, or `--pipeline` for the decimal control
with the original exponential tilt.
For the two standalone witness checks without Mathlib use
`python radius_witness.py`.

    python radius_slots.py --core --prune-cover --cover-lean --cells /tmp/cells0.json
    python radius_slots.py --rungs --prune-cover --cover-lean --cells /tmp/cells1.json
    taskset -c 3 python radius_local.py ../../../.lake/fastcert --replay --pair-rows --word-cost --cells /tmp/cells0.json /tmp/cells1.json

Use `--aux-powers --aux-scores` in place of `--pair-rows` for the
earlier auxiliary control. Omit `--word-cost` to skip the three
synthetic correction measurements. Use `--power-blocks` for the
standalone power comparison. The optional `--replay` flag times
the kernel pass. Add
`--aux-direct` to reproduce the 133-cell direct comparison. The optional
`--aux-powers` and `--aux-scores` flags add their respective diagnostic
modules after the source total is printed and before kernel replay.
The optional `--cells` arguments save the two grids and compile
a separate comparison module after reporting the source total.
Its data are omitted from the projected certificate.

# Two divisions for every auxiliary power

For an endpoint z in units of M and any exponent n, write
x = (M−z)/M and n = 64q+r with 0 ≤ r < 64. Use

    A = ⌊M (M−z)⁶⁴ / M⁶⁴⌋
    B = ⌊M A^q (M−z)^r / M^(q+r)⌋.

Every trial at the same endpoint uses the same A. There are two
integer divisions and no recursion over the bits of n. For the
auxiliary exponents below 32,768 the largest denominator is M^574.
Zero exponents and the endpoints z = 0 and z = M use the same formula.

## Error

For 0 ≤ v ≤ u ≤ 1, expanding the last factor gives

    u^(q+1)−v^(q+1) = u(u^q−v^q) + (u−v)v^q ≤ (q+1)(u−v).

The induction starts at zero. Take u = x⁶⁴ and v = A/M. The lost
fraction is less than 1/M. Multiplying the power difference by x^r
can only decrease it. The last floor loses less than one unit. Thus

    B ≤ M x^n ≤ min(M, B+q+1).

This is a uniform allowance for the [scaled auxiliary calculation](RadiusScaled.md).
All logarithms, trial weights and crossing brackets stay fixed.

## Cost on all crossings

The [Lean proof](RadiusPowerBlock.lean) checks the enclosure for any
positive scale M and any exponent. The [pair chord](RadiusPairChord.md)
replay uses this formula at 1,229 endpoints. The same 15,834 cells
pass. Add `--power-blocks --replay` to the [local build](RadiusPipeline.md#reproduce)
to compare both power algorithms against their own Python references
on all 47,127 distinct inputs, in the same order and batches of 64.
A local kernel replay took 3.635 seconds for repeated squaring
including its zero shortcut and 0.920 seconds for the block formula
without a shortcut. Checking the generic block proof took 20 ms.
The comparison includes unpacking inputs and matching expected
integers. It excludes the use of these numbers in the cell scores.

## A natural number calculation for whole cells

The [pair chord](RadiusPairChord.md) fixes the signs of all columns.
Keep a positive and negative part for the error W until the end.
For the errors on yH, write the hit error as A = P−N with
P,N ≥ 0. Then

    max(l A,h A) = h (P−N)₊ − l (N−P)₊.

Use natural subtraction for each positive part. The other summand,
Δ times an endpoint difference of hits, uses just the deficits
1−H. The constants cancel. Each endpoint lower bound on H or T
can be clipped at zero, since the true quantities are nonnegative.
The same is true of upper bounds. Use the original deficits in the
error calculation. For U the power upper error, clipping at zero
also preserves its direction. All products used for these operations
are nonnegative.

Given the crossing prices, compute the early slope once. For each
trial only the late slope depends on the interval. Accumulate six
natural numbers over the trials. These are the two endpoint
payments, the two error parts and the coefficients of −h_b and
−D(b) coming from late slopes. Add the common terms last. If an
endpoint gives credits C and debits D and the shared error is P−N,
test

    4 C > 4 D + (P−N)₊.

Both endpoints must pass. No bias or upper bound on the magnitude
of a signed quantity is required.

## Complete arithmetic replay

[RadiusPairCheck.lean](RadiusPairCheck.lean) implements these
comparisons using the two-division powers. The [point lemma](RadiusPairPoint.lean)
bounds the hit deficits, scaled prefix sums, previous hit and power
inputs for every endpoint, including zero and M. Per crossing, the
[generator](radius_scaled_kernel.py) supplies one list of prices and
one integer containing all successive cut points in 47-bit fields.
For the final exclusion the upper price and trial list are zero and
empty respectively. A dummy upper index of two keeps all power
arguments in range.

Lean checks that the first cut is zero, the last cut is M and each
step increases strictly and passes the comparison. The theorem
`PairCheck.cover` gives a passing cell containing any real point in
[0,M]. This replaces the joint tree identity for this checker.
The proof needs no agreement between the new partition and any
earlier partition.

Add `--pair-rows --replay` to the [local build](RadiusPipeline.md#reproduce).
The 11 generated modules contain 326 crossing definitions and
326 kernel-checked conjunctions covering all 15,834 cells and both
endpoints. Together they used 378,952 source bytes, 42.72 seconds
of sequential Lean calls and 27.49 seconds of local kernel replay.
The timing includes derivation of the powers, grid indices, debit
slopes, signed corrections and both scores. There is no separate
power comparison to add to that time.

Those figures describe the first version of the checker. The current
generator also derives a real score theorem for each crossing.

## Use both margins of the same chord

Write A and B for the signed lower scores at the left and right
endpoints after clearing a common positive denominator. Write W ≥ 0
for the upper error coefficient. At parameter t in [0,1] we need

    (1−t)A + tB − t(1−t)W > 0.

The old test requires 4 min(A,B) > W. Instead use the strict form
of the [clipping chord inequality](RadiusWide.md). Compute a and b
by natural subtraction of debit from credit, then check only

    max(0,W−a−b)² < 4ab.

The right side must be positive, so neither subtraction was truncated
and a = A, b = B. Write u = 1−t. The target becomes
A u² + B t² − (W−A−B)ut. At either endpoint it is positive.
In the interior the square of A u² + B t² exceeds
max(0,W−A−B)² u²t² because the difference is

    (A u² − B t²)² + (4AB − max(0,W−A−B)²)u²t².

This single comparison includes every cell accepted by the old test,
since W−A−B < 2 min(A,B) in that case.

The endpoints in each crossing need only form an increasing list
from zero to M. Choose the next width by halving until a comparison
passes, doubling while it still passes, then trying four bisections.
Use the previous width as the next initial guess. We need no
monotonicity of the test as a function of width. Only the retained
intervals enter the Lean proof.

## One pair of error bounds for both columns

Take a trial length n+2, d = h−l in grid units, k = (n+1)d
and r = nd. Write a and b for the left and right point records in
[PairPoint](RadiusPairPoint.lean). Their p and big fields enclose
the current power multiplied by M². Their upper fields bound the
preceding power multiplied by M. Consequently

    D₋ = a.p−b.big ≤ M² diff ≤ D₊ = a.big−b.p,
    U = max(0,k a.upper−D₋),    V = max(0,D₋−k b.upper).

The [power identities](RadiusAuxPower.lean) give M² price(l) ≤ U
and V ≤ M² price(h). The latter uses nonnegativity of price(h).
Substitute these bounds in the two [hit](RadiusAuxTotals.lean)
and two [scaled prefix](RadiusScaled.lean) error coefficients. After
multiplying by M³ their respective upper bounds are

| Direction | Hit | Scaled prefix |
|---|---|---|
| Positive | k D₊ − (M+n l+l)V | (2M+n h)U − r D₋ |
| Negative | (M+n h+h)U − k D₋ | r D₊ − (2M+n l)V |

These are signed differences. Keeping the two summands in separate
natural numbers allows cancellation across all trials before applying
the chord test. The derivation covers l = 0 and n = 0 directly.

For the terms multiplied by the site frequency, use the product
identity for interpolation error. If P−N is the signed upper
coefficient for a hit, multiplying by any grid coordinate between
l and h gives at most

    h max(P−N,0) − l max(N−P,0).

Indeed P−N is the difference of those two nonnegative parts.
The extra term in the product identity is d times the directed
change in hit, given by subtracting the endpoint deficits in reverse
order. This raises the scale to M⁴ and treats either sign uniformly.

## What Lean proves for the generated rows

The [strict margin lemma](RadiusPairMargin.lean) handles natural
subtraction and instantiates the strict quadratic inequality.
[Column](RadiusPairColumn.lean) and [Weighted](RadiusPairWeighted.lean)
prove the four bounds above and their frequency-weighted versions.
[Lower](RadiusPairLower.lean) carries two endpoint inequalities and
one signed error inequality through addition and nonnegative scaling.
[Offers](RadiusPairOffers.lean) applies this rule to the entire trial
list, including the empty list for the final exclusion. The
[score](RadiusPairScore.lean) and [row](RadiusPairRow.lean) proofs
turn the executable comparison and the cover into

    ∀ x ∈ [0,1], ∃ l < h ≤ M,  l/M ≤ x ≤ h/M  and  0 < law(l,h,x).

The generator proves this statement as `Row.Passes` for all 326
rows. At positive frequency [site_income](RadiusPairIncome.lean)
removes the factor M⁴ x. At zero the polynomial assertion still
holds and no cancellation is performed.

The 9,554 adaptive cells use 6,975 intervals on L0 and 2,579 on L1.
The same width search with the old sign test needed 10,780 cells.
Using the stricter quadratic analysis on the original midpoint tree
alone needed 14,111. To reproduce the adaptive partition run
`python radius_scaled.py --crossing --adaptive`. The combined
build uses it with `--wide --pair-rows`.

## From a passing row to a trial

At each site choose any covering interval, including at frequency zero.
Its early and late grid indices give [secant bounds](RadiusPairLines.lean)
on the clipping losses. Each trial keeps its original price and uses
the late slope for this site. Sum over trials first. The resulting
[shared columns](RadiusPairSite.lean) have the same coefficients as the
integer calculation, except for the support and cash floors, which
only lower the score. The [comparison](RadiusPairCompare.lean) divides
by the frequency only where it is positive.

Now average over sites. Zero frequencies carry zero mass. The dual
terms have nonpositive mean and the [expected reward](RadiusPairReward.lean)
bounds each trial payment from above. Hence the sum of trial earnings
is strictly positive. For an empty sum this excludes the crossing.
Otherwise at least one trial earns a positive amount.

Lean proves [this implication](RadiusPairResult.lean) for any passing
row satisfying [Matches](RadiusPairMatching.lean), the crossing and
moment hypotheses, and the trial length restrictions. The [catalog calculation](RadiusPairCatalog.lean)
constructs the support floor, the shared agreement coefficient and
the single signed cash division. Each [book](RadiusPairBook.lean)
starts from trial lengths, weights, coefficients and fees. Lean
recomputes the rounded prices and checks the length restrictions.
The [rounding argument](RadiusPairUnround.lean) uses nonnegativity
of the true expected rewards before undoing the integer floors.

Start at c = 2, where the mean two-hit probability is at most the
mean frequency. If the late mean reaches k/m, apply the current row.
Otherwise its late index becomes the next early index. The last row
has no trials and no late price. This [induction](RadiusPairRoute.lean)
needs no search. The [scalar reduction](RadiusPairScalar.lean) takes
exactly m marks from each candidate polynomial. The [protocol certificates](radius_pair_cert.py)
supply the upper bound on the unrounded scores as follows.

## One protocol per distinct auxiliary trial

Let o be the odds of a later hit and q the probability of a nonempty
mask. Put Z = (1+o)ᵗ−1−to. For the second hit at index i and any
specified earlier first hit assign probability

    qᵢ = q o² (1+o)^(t−i−1) / Z.

Summing i qᵢ gives q. Indeed the normalizer grows from Zₜ to
(1+o)Zₜ + to² on adding a slot. The [suffix](RadiusPairMask.lean)
at slot i is −(t−i) log₂(1+o). Adding the next suffix to the
log price of qᵢ/(1−q) cancels the entire i dependence. For odds
a/d the [integer normalizer](RadiusPairOdds.lean) is
(d+a)ᵗ−d^(t−1)(d+ta), so the same directed log table suffices.

Keep the first clipping price P−F and subtract it from the second
price C. Since the one-hit clipped count dominates the two-hit
clipped count, charging C only on the latter is conservative.
For the pair payment telescope hᵢ₊₁−hᵢ = y(gᵢ−hᵢ) with one-hit
tail g and two-hit tail h. This gives hₜ/y on every positive-mass
site. The [payment proof](RadiusPairSlot.lean) and
[mean inequality](RadiusPairProtocol.lean) then apply the same
deletion estimate as the main layers. The [fee check](RadiusPairTicket.lean)
reserves 280 bits, seven per paid slot and 160 m binom(t,2)/2⁴⁸
for repeats.

The generator reuses the [shortening paths](radius_shortening.py)
for each row with only earlier list bounds available. Lean checks
all coefficients and verifies that every trial in every mixture
matches one certified experiment after removing the weight. The
[union bound](RadiusExperiment.lean) pays for each experiment once,
including trials used in several crossing rows. The generated theorems
`RadiusPairProof0.auxiliary` and `RadiusPairProof1.auxiliary` give
all 28 scalar bounds outside the respective exceptional sets, with
factors 334 and 124 multiplying 2⁻²⁸⁰. Each bound holds simultaneously
on every subset of sites with distinct evaluation points. At a
shortening step use the subset already exposed. This needs no
conditioning on the rest of the site draws.

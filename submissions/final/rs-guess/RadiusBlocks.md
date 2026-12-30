# Two blocks for the auxiliary clipping proof

The [sparse certificate](RadiusSparse.md) uses the same 28 auxiliary
statements as before. The following argument changes how we prove them.
The main trials, shortening prices, agreement thresholds and list sizes
are unchanged.

The [frequency-scaled version](RadiusScaled.md) keeps both blocks and
uses the same chord calculation on every interval, including zero.

The [pair chord](RadiusPairChord.md) changes the middle block by
interpolating in i(i−1). It keeps the same debit proof.

## Charge the history variance once

Use the [auxiliary trial](RadiusChecks.md#auxiliary-rows) of length t.
Write L for the row exponent, η = 1/L, a = k/m, and hᵢ(y) for the
two-hit tail in i independent draws. Let μᵢ = E hᵢ, where E is the
site average. In [§5](Radius.md#5-a-single-variance-calculation-for-both-hit-thresholds)
the fraction Xᵢ of late hits in the next label satisfies

    Var Xᵢ ≤ V + η E vᵢ,    V = η/4,    vᵢ = hᵢ(1−hᵢ)y/(1−y).

Indeed the variance conditional on the history is at most η/4 and the
variance of its conditional mean is at most η E vᵢ. Write gᵢ for
the one-hit tail. Both tails lie in [0,1] by
the one-step recurrence. Put Rᵢ = 2−gᵢ−hᵢ. Then

    Rᵢ − Rᵢ₊₁ = y(1−hᵢ),     R₂ = 2(1−y).

The first two vᵢ vanish. For i ≥ 2 we have
(1−y)vᵢ ≤ Rᵢ−Rᵢ₊₁. Sum and cancel 1−y to get **Σ vᵢ ≤ 2**.
When y = 1 all vᵢ are zero by definition. Thus the whole history
charge uses the same tail recurrence as the main proof.

## A polynomial test for the clipping loss

Use a nonnegative debit d at distance z ≥ 0. Require only

    4d(z+d) ≥ V.

This condition survives **any weighted average**. To see it, put
A = 2d, B = 2(z+d), and m = E A. Since AB ≥ V > 0, A and m
are positive. The identity

    A(VA − 2Vm + Bm²) = V(A−m)² + (AB−V)m² ≥ 0

gives VA − 2Vm + Bm² ≥ 0. Average and divide by m to get
m E B ≥ V. This same argument handles interpolation between two
endpoints and averaging over sites. Increasing z preserves the test.

For slot i let z = |μᵢ−a| and take d to be its mean debit. Put
e = η E vᵢ. Choose a common nonnegative r with 16r²V ≥ 1.
Then (z+2d)² ≥ z²+V, so 4r(z+2d) ≥ 1. Expanding one more square gives

    (z+2d+2re)² ≥ z²+V+e ≥ E (Xᵢ−a)² ≥ (E |Xᵢ−a|)².

Since 2 min(Xᵢ,a) = Xᵢ+a−|Xᵢ−a|, this gives
E min(Xᵢ,a) ≥ min(μᵢ,a) − d − re. The total variance
debit is at most 2rη. Thus the supplied trial debit δ need only
satisfy δ ≥ 0 and Lδ² ≥ 1. Take r = Lδ/2.

For the Lean proof put b = z+2d+2re > 0. For a history with
conditional mean S the conditional clipping reward is at least

    q(S) = (S+a)/2 − (b²+(S−a)²+V)/(4b).

Indeed 2b|Xᵢ−a| ≤ b²+(Xᵢ−a)². This is exactly the quadratic
form in the main history lemma. That lemma gives q(μᵢ)−e/(4b),
which is at least (μᵢ+a−b)/2 by the square bound. This route
avoids constructing a second probability space for histories.

[RadiusAuxDebit.lean](RadiusAuxDebit.lean) proves the product
averaging lemma and the square expansion for the variance charge.
[RadiusAuxHistory.lean](RadiusAuxHistory.lean) checks the telescoping
bound and the conditional quadratic. [RadiusAuxTrial.lean](RadiusAuxTrial.lean)
combines these into the trial inequality for any admissible debits.

## Replace every internal slot by two secants

Let D(t) = Σ_{i<t} hᵢ. Use the same bracket μ_c ≤ a ≤ μ_b as in
the original proof. Each trial has t ≤ c or t ≥ b. The sum of clipped
means is bounded below by the site average of

    D(t)                                         if t ≤ c,
    D(b) + (t−c−1)a − (b−c−1)h_b                 if t ≥ b.

This follows by charging at most μ_b−a for each index strictly between
c and b. For the debit sum set e = min(t,c). The following arguments zᵢ
are nonnegative and have mean at most |μᵢ−a| by monotonicity of the
hit tails.

| Range | zᵢ | Sum Z of the arguments |
|---|---|---|
| 0 ≤ i < e | h_c − hᵢ | e h_c − D(e) |
| c ≤ i < b, when t ≥ b | 0 | 0 |
| b ≤ i < t, when t > b | hᵢ − h_b | D(t) − D(b) − (t−b)h_b |

On a block of n indices with zᵢ in [u,v], choose endpoint debits
dᵤ ≥ dᵥ ≥ 0 passing the polynomial test. Interpolate them linearly.
The averaging identity proves the test first at each site and then
at the mean. Increasing the mean argument to |μᵢ−a| finishes the
slot bound. The total contribution after subtracting the debits is

    −n dᵤ + (Z−nu)(dᵤ−dᵥ)/(v−u).

For u = v use −n dᵤ. Only two nonconstant blocks remain, regardless
of t. On a frequency interval [l,h] take the early range from
max(0,h_c(l)−h_{e−1}(h)) to h_c(h) and the late range from zero
to h_{t−1}(h)−h_b(l). These bounds use monotonicity in i and y.
The correction is affine in Z with nonnegative slope, so a lower
affine bound on Z suffices, even if its endpoint entries are negative.

## One interpolation bound for every trial length

Use one common interpolation parameter θ on a frequency interval
[l,h] with 0 < l < h ≤ 1. Put y = (1−θ)l+θh, Δ = h−l, u = θ(1−θ)
and let C f denote the chord (1−θ)f(l)+θf(h). For n = t−1 define

    pₙ(y) = (1−y)ⁿ,    sₙ(y) = Σ_{i<n} pᵢ(y).

Write δf = f(l)−f(h) and E f = C f−f(y). Both powers and sums
decrease with y. One multiplication identity gives

    E pₙ₊₁ = (1−y) E pₙ + u Δ δpₙ.

Start L₀ = U₀ = 0. Use the same recurrence with u removed and
1−y replaced by 1−h for L and 1−l for U. All terms are nonnegative,
so induction gives u Lₙ ≤ E pₙ ≤ u Uₙ. Summing gives identical
bounds for E sₙ with Lˢ, Uˢ the sums over i < n. We can compute all
four numbers from the two endpoints. For n ≥ 1 they are

    Uₙ = Δ n pₙ₋₁(l) − δpₙ,       Lₙ = δpₙ − Δ n pₙ₋₁(h),
    Uˢ = (Δ δsₙ − Uₙ)/l,          Lˢ = (Δ δsₙ − Lₙ)/h.

The first line satisfies the two recurrences. The second follows
by summing their differences, for example Uᵢ₊₁−Uᵢ = Δ δpᵢ−l Uᵢ.
No derivative or estimate of a binomial mass is required.

Write p = pₙ and s = sₙ. For t ≥ 1 the three inputs are

    hₜ = 1−(1+ny)p,    D(t) = t−2s+(n−1)p,    hₜ/y = s−np.

The first identity is the two-hit tail. The second follows by
telescoping D(t+1)−D(t) = hₜ with D(1) = 0. The third uses ys = 1−p.
For t = 0 and t = 1 all three inputs vanish. For larger t the exact
tail error is E hₜ = u n Δ δp − (1+ny) E p. Substitution gives the
following directed chord corrections. Take the positive part of
each entry and divide by four, since u ≤ 1/4.

| Input | Subtract for lower | Add for upper |
|---|---:|---:|
| hₜ | n Δ δp − (1+nl)Lₙ | (1+nh)Uₙ − n Δ δp |
| D(t) | (n−1)Uₙ − 2Lˢ | 2Uˢ − (n−1)Lₙ |
| hₜ/y | Uˢ − n Lₙ | unused |

Apply each correction to both endpoints. All trial terms now use
totals. The trial prices below absorb the division by t. Secants consume
the lower affine block sums, even at negative endpoint values.
The support term uses the [midpoint tangent](RadiusChords.md#constructing-the-pairs).
Two positive endpoint scores prove the sign on the whole interval.
At l = 0 use the support mass divided by h for the support constraint,
zero for nonnegative lower terms, h_b(h) for the upper tail and
−t d₀ for the debit penalty. The final crossing exclusion has no trials.

## One direction of rounding for powers

At an integer frequency Z in scale M = 10¹⁴, take x = 1−Z/M.
For exponent i ≥ 1 start with the exact base M−Z and multiply
by repeated squaring, rounding down after each scaled product.
The result a satisfies

    a ≤ M xⁱ ≤ a+i−1.

Indeed for two subpowers X,Y with approximations a,b the unrounded
product loss is (M X−a)Y + (a/M)(M Y−b). Both multipliers are in
[0,1], so losses add. The last floor adds at most one unit. This
induction works for any multiplication tree, including a reused
square. The zeroth power is exact.

Compute pₙ₋₁ once, then pₙ by one multiplication. Use i units
of slack at exponent i and cap the upper bound at M. Recover sₙ
from (1−pₙ)/y by directed division. These enclosures feed both the
endpoint formulas and their corrections. Use the opposite bound
when subtracting, including in the two formulas for the sum prices.
The replay keeps all mixed terms in integer units until division.

For M = 10¹⁴ skip the entire power calculation when i Z ≥ 33 M.
Indeed (1−Z/M)ⁱ ≤ exp(−i Z/M) and exp(33) > (8/3)³³ > M.
The downward rounded natural number is forced to be zero. The same
upper allowance applies, so this shortcut changes no score.
[RadiusAuxZero.lean](RadiusAuxZero.lean) proves that the quick test
agrees with the original calculation. Python evaluates the powers
without this shortcut as a cross-check.

### Five signed endpoint bounds from one power

At 0 < Z ≤ M let n = t−1 ≥ 1 and x = Z/M. Use the existing
lower power for exponent n−1. One more rounded multiplication
gives p ≤ M Pₙ(x) ≤ P = min(M,p+n). The geometric sum bounds
are s = ⌊(M−P)M/Z⌋ and S = ⌈(M−p)M/Z⌉. Substitute these two
enclosures into the three identities above. In units of M we get

| Quantity | Lower | Upper |
|---|---|---|
| hₜ | M−⌈(M+nZ)P/M⌉ | M−⌊(M+nZ)p/M⌋ |
| Dₜ | tM−2S+(n−1)p | tM−2s+(n−1)P |
| hₜ/x | s−nP | unused |

All coefficients have fixed signs because n ≥ 1. Subtractions
in these expressions are signed, so even a negative lower bound
is valid. At t = 1 all three quantities vanish. In particular
the range tests can share the same two hit columns with the
score calculation.

### Clear the chord denominators before rounding

Write L,H for the integer frequencies, d = H−L > 0, and let
p⁻,p⁺ bound M δp, s⁻,s⁺ bound M δs by endpoint subtraction.
Write a,A and b,B for lower and upper bounds on M n Pₙ₋₁ at
L and H respectively. Use the same powers as the endpoint tests.
The following four signed integers bound the recurrence prices.

    U = d A − M p⁻                    ≥ M² Uₙ
    V = max(0, M p⁻ − d B)            ≤ M² Lₙ
    R = d s⁺ − d a + M p⁺             ≥ M L Uˢ
    S = max(0, d s⁻ − M p⁺ + d b)     ≤ M H Lˢ

The last two lines use the opposite directions of the power
price bounds because the sum identities subtract those prices.
The two maxima use nonnegativity of the recurrence. Substituting
in the five chord corrections and clearing denominators gives
these numerators and positive denominators for offsets in units of M.

| Offset | Numerator | Denominator |
|---|---|---|
| Lower hit | n d p⁺ M − (M+nL)V | 4M² |
| Upper hit | (M+nH)U − n d p⁻ M | 4M² |
| Lower marks | (n−1) U H − 2 S M | 4 M H |
| Upper marks | 2 R M − (n−1) V L | 4 M L |
| Lower pairs | R M − n V L | 4 M L |

Take the positive part of each numerator and round its quotient
up once. All intermediate steps are integer additions, products,
subtractions and maxima. This avoids signed division and intermediate
rounding in the four prices. In the Python replay the five
ceilings replace 13 divisions per nontrivial correction. The new
offsets never exceeded their predecessors on 107,709 distinct
inputs, including rejected cells. All 25,360 accepted cells
remained unchanged.

### Use natural subtraction for all five offsets

[The natural-number calculation](RadiusAuxNatural.lean) groups the
positive terms and the negative terms in each numerator before
subtracting. Natural subtraction returns the positive part of the
difference. In V and S that is exactly the required maximum. In U
and R it is exact because each bounds a nonnegative recurrence
price from above. For example, with p and Q the lower left and
upper right powers in units of M, compute U as

    (d A + M Q) − M p.

Never truncate p−Q before expanding it. The same rule applies to
the final five numerators, where taking the positive part is already
required. Lean proves equality with the signed formulas on every
valid cell, including the zero exponent. The score checker uses
the natural calculation.

## Integer witnesses without a square root per endpoint

In integer units with scale M and argument X ≥ 0,
a sufficient check on a proposed integer debit D is

    16 L D (X+D) ≥ M².

For a pair X ≤ Y require Dₓ ≥ Dᵧ. Interpolate the scaled debits with
slope magnitude (Dₓ−Dᵧ)/(Y−X), interpreted as zero on a singleton.
The single endpoint condition then suffices for a singleton.
The slope check guarantees that decreasing the block argument sum
can only decrease the claimed reward.

Only L = 80, 120, 140 occur in the auxiliary rows. Take
M = 10¹⁴ and use a uniform grid of 1,024 subintervals of [0,1].
Round each lower argument down and each upper argument up to this
grid **before** choosing the secant. This widens its domain while
preserving the sign of its slope. The argument sum Z still uses
the original bounds. One table of 1,025 debits per L suffices.

Check the product inequality at every grid point and check the
order of adjacent debits. By transitivity every pair of ordered
grid indices gives a valid secant. A lookup needs no square root
or separate proof of its endpoint prices. Each integer fits in
44 bits. Pack the debits in increasing grid order, low bits first.

[RadiusAuxInteger.lean](RadiusAuxInteger.lean) proves that each
ordered pair from a checked table gives a valid line.
[RadiusAuxSecant.lean](RadiusAuxSecant.lean) proves the product
bound all along that line. [RadiusAuxBracket.lean](RadiusAuxBracket.lean)
and [RadiusAuxBlocks.lean](RadiusAuxBlocks.lean) derive the whole
two-block estimate for any bracket and trial length satisfying
the conditions above. Only the extreme arguments of each block
need to lie in the supplied line domain.

[RadiusAuxPower.lean](RadiusAuxPower.lean) checks the recurrence and
the endpoint formulas. [RadiusAuxTotals.lean](RadiusAuxTotals.lean)
proves all five directed chord bounds and the identities for the
two-hit tail and its sum. [RadiusAuxFloor.lean](RadiusAuxFloor.lean)
and [RadiusAuxPoint.lean](RadiusAuxPoint.lean) prove the power and
geometric sum enclosures. [RadiusAuxAffine.lean](RadiusAuxAffine.lean)
combines the five bounds. [RadiusAuxBounds.lean](RadiusAuxBounds.lean)
encloses the endpoint values. [RadiusAuxPrices.lean](RadiusAuxPrices.lean)
proves the cleared inequalities, [RadiusAuxInputs.lean](RadiusAuxInputs.lean)
supplies their integer bounds and [RadiusAuxOffsets.lean](RadiusAuxOffsets.lean)
proves the five ceilings. [RadiusAuxRounded.lean](RadiusAuxRounded.lean)
passes those bounds to the weighted real score, including the
choice of direction for the signed marks coefficient.

## One early secant per crossing

The supplied trials satisfy the stronger condition **t = c or t ≥ b**.
This is checked when reading the rows. Thus every trial at a crossing
has the same early block of c slots. Write H = h_c, B = h_b,
Dᵢ = D(i) and d₀ for the debit at argument zero. At each frequency
cell use the early debit line e−s x on the shared early range.
Each late debit line d₀−rₜ x starts at zero. Use rₜ = 0 for t ≤ b.
The common early contribution is

    E = s(c H − D_c) − c e.

Use the 7(t−1) fee of [§3](Radius.md) in the constant term.
Subtract the single history charge δ from each trial. Before that
charge the lower bound on the clipped sum is E plus

    D_c                                                    for t = c,
    (1−rₜ)D_b + rₜ Dₜ + (t−c−1)a − (t−c)d₀
      − (b−c−1 + (t−b)rₜ)B                               for t ≥ b.

This follows by expanding the two block sums. In the late case the
middle block and the intercept of the late line together charge
(t−c)d₀. Only the late slope depends on t.

Let S = 2²⁴. Round each slope magnitude **down** to a multiple of
1/S and cap it at one, keeping the debit fixed at the lower end of
its interval. This increases the debit everywhere in that interval.
Equivalently, d(x) = d(u)−s(x−u) only increases as s decreases.
The late line needs only its upper grid index, so the 1,025 rounded
late slopes for each L can be computed once. Select the bounds for
the lines using the actual endpoint enclosures of the tails, before
the chord corrections. The extrema h_{t−1} at the upper frequency
use p_{t−2} already obtained in computing hₜ. The same applies at c.
This avoids a second power calculation for each trial.

## Collect the weights before evaluating the endpoints

Use the [constant-price trial](RadiusChecks.md#auxiliary-rows)
with the seven-bit fee per round from §3. For each trial with
weight w and integer prices A, β, C, form the nonnegative integers

    Rₜ = ⌊w A/t⌋,    Vₜ = ⌊w β/t⌋,    Jₜ = ⌊w C/t⌋.

The three true rewards (pair count, late count and clipped count)
are nonnegative. Reduce their prices first, then substitute lower
bounds. A signed lower bound may itself be negative. The separate
fee already includes division by t and is multiplied by w directly.

Put J = Σ Jₜ and use a subscript + on sums over t ≥ b. With the
trial-independent constraint prices kept separate, the trial sum
at a site has the following columns.

| Input | Coefficient |
|---|---:|
| hₜ/y | Rₜ |
| Dₜ | Vₜ + Jₜ rₜ |
| H | c s J |
| B | −Σ₊ Jₜ (b−c−1 + (t−b)rₜ) |
| D_c | Σ_{t=c} Jₜ − s J |
| D_b | Σ₊ Jₜ (1−rₜ) |

The constant is the weighted fee minus J(δ+c e) plus
Σ₊ Jₜ ((t−c−1)a−(t−c)d₀). Collect the multiples of a before
rounding. Write S = 2²⁴ for the price scale and M = 10¹⁴ for
the frequency scale. The four nonnegative integer dual weights
p,y,h,l multiply the support, frequency, early and late constraints
at scale S. After multiplying the full sum by SM, the coefficient
of Ma is the signed integer

    K = S Σ₊ Jₜ (t−c−1) + S²(l−y−h).

Use ⌊K M k/m⌋ once per crossing. Since m > 0, Euclidean
division gives a lower bound for either sign of K. This cannot
weaken the old comparison. Each previously rounded contribution
was an integer lower bound on its own summand, so their sum is
at most the floor of the total. The support input is rounded down
separately because it varies between endpoints. Its weight is
nonnegative. All other column operations are exact. Collecting
the agreement terms improved 25,341 of the 25,360 score pairs.
It left the other 19 and the coverage tree unchanged.

The [integer score proof](RadiusAuxSum.lean) scales the trial
and dual sums together. The [sign check](RadiusAuxCheck.lean)
uses the sign of the integer D_c coefficient to choose the correct
input direction. [The cell theorem](RadiusAuxCell.lean) reads the
line prices from the table and connects this calculation to
`ValidCell`. It assumes the repriced offers, row parameters and
table. Its conclusion does not depend on supplied endpoint values.
The current [direct pilot](RadiusPipeline.md#cost-of-deriving-the-columns)
checks only a sample because replaying this calculation independently
for each cell is expensive.

Only the extra D_c coefficient
has an undetermined sign. Use its upper input bound when negative.
For the interval touching zero use the same sum twice. The support
input is the support mass divided by the upper frequency, minus
one. Use zero for the frequency, H, all pair totals and all D
inputs. Use h_b at the upper frequency as the bound on B. Both
debit lines are constant d₀ over [0,1]. This is admissible by the
product test at zero and monotonicity in the argument. In particular
s = 0 makes the D_c coefficient nonnegative. This handles the
interval without dividing by its lower frequency.

Here is an algebraic check of the ordering used at zero. Set
Pₙ(x) = (1−x)ⁿ and Hₙ(x) = h_{n+1}(x). Then

    H₀ = 0,     Hₙ₊₁ = (1−x) Hₙ + x (1−Pₙ₊₁).

Both inputs to this weighted average are increasing on [0,1] by
induction, and the second exceeds the first by (n+1)x Pₙ.
Thus increasing x first in the inputs and then in the weights
can only raise the average. Since Hₙ(0) = 0, the pair ratios
Hₙ(x)/x for x > 0 and the prefix sums D are nonnegative.
All four dual prices are nonnegative. For 0 < x ≤ u the support
term is at least ρ/u−1 and H_{b−1}(x) ≤ H_{b−1}(u).
The same column comparison as for positive cells now applies with
s = 0, including when there are no trials.

## Debit ranges from the same endpoints

Write Hₙ(x) = h_{n+1}(x), with natural subtraction in subscripts.
Both h₀ and h₁ vanish, so h_{t−1} = H_{t−2} also when t = 1.
For x in [l,u], every early difference is between

    max(0, H_{c−1}(l) − H_{c−2}(u))    and    H_{c−1}(u).

For t > b every late difference lies between 0 and
H_{t−2}(u) − H_{b−1}(l). This follows by monotonicity in the
slot index and in frequency. The early range is independent of
the trial because c ≤ t. The same inequalities cover the origin
using [0,1] for both lines. No additional division or power is
needed to cover inactive sites.

The [grid proof](RadiusAuxGrid.lean) rounds a signed lower
difference down after taking its positive part, and rounds upper
bounds up in the same grid. No separate index certificates are
necessary. Cap the upper index at 1,024 because each argument is
at most one. Reduce the lower index to the upper index if needed.
This can only weaken the lower bound. At the origin, or for an
unused late block, take the constant line d₀ over [0,1]. It passes
the product test at both ends by monotonicity in the argument.

## One cover for all crossings

Enumerate the crossings in layer, row and bracket order, including
the final bracket of each row. Use the same [midpoint tree](RadiusCover.lean)
as for the main proof, now with root [0,10¹⁴]. At each node set bit
i exactly when crossing i accepts that interval. Compute the coverage
mask from the leaves upwards by taking the node mask union the
intersection of its children's coverage masks. This works even if a
coarse interval for one crossing contains many finer intervals for
another.

For a fixed crossing and positive frequency x, let the assertion on
[l,h] be that l ≤ 10¹⁴x ≤ h implies the existence of an accepted
cell containing x, with its own choice of debit lines. Two adjacent
assertions imply their union by comparing 10¹⁴x to the common end.
Consequently all bits at the root give the required witnesses for
every positive frequency up to one. The assertion never requests
that the children use the same lines. The mask identity certifies
coverage independently of the local arithmetic obligations.

The [generator](radius_aux_kernel.py) checks that each row visits
its brackets in order and that consecutive cells meet without gaps.
Its 2,357-node tree uses 186,133 source bytes. Lean checked the
503-bit root identity. [The resulting theorem](RadiusAuxCover.lean)
chooses the debit lines separately at every site and gives a trial
with positive clipped reward score. The `of_scores` theorem supplies
`ValidCell` from the common table, trial metadata and the signs of
the rounded comparisons. The remaining hypotheses include the
crossing and frequency mean bounds, and the history charge bound.
[The range lemma](RadiusAuxRanges.lean) reduces the debit cover
inside this theorem to endpoint inequalities.
[The line construction](RadiusAuxLines.lean) discharges those
inequalities for the rounded grid choices. For support,
the site weight x/m times ρ/x is at most ρ/m, also when x = 0.
Summing gives the required upper bound of one if nρ ≤ m.

## From a checked interval to a trial

[The interval theorem](RadiusAuxOrigin.lean) accepts one origin
comparison or two positive-frequency endpoint comparisons.
For l < u take θ = (x−l)/(u−l). For a singleton take θ = 0.
The recurrence for the chord prices depends only on l and u.
Consequently the comparisons can be checked before x is known.

To [average these inequalities](RadiusAuxMean.lean), choose a
covering interval separately for each site of positive mass. Keep
the trial lengths, fees and reward coefficients fixed. Only the
debit lines vary with the site. Expanding the collected columns
gives the sum over trials of

    fee + R hₜ(x)/x + V Dₜ(x) + J (markBound + gain − δ).

Add the four dual terms and average over sites. Their combined
mean is nonpositive by the support, frequency and two crossing
inequalities. When there is no upper crossing, its price is zero.
The total mean is strictly positive because the site weights sum
to one and every positive-weight site has a strict comparison.
Interchange the two finite sums. Some trial therefore has positive
mean, which also rules out the empty terminal trial set.

For that trial, apply the two-block inequality to its own lines
at each site. This replaces the mean of markBound + gain − δ
by an upper bound, the sum of clipped rewards. Since J ≥ 0,
the resulting trial score is still positive. This last step needs
valid debit ranges at every site, including zero-weight sites.
Only the strict sign check can skip zero-weight sites.

## Checking two endpoint sums together

After collecting, put the sign of each coefficient on its input.
Write the two scores as f + Σ wᵢ xᵢ and f + Σ wᵢ yᵢ, where each
wᵢ is nonnegative. Choose Q = 2⁶³, K = 2¹⁶⁸ and B = 2¹⁷⁶.
For the arithmetic comparison use these bounds

    −K ≤ f < K,     −Q ≤ xᵢ,yᵢ < Q,     Σ wᵢ < 2¹⁰¹.

Pack the two shifted inputs as xᵢ+Q + B(yᵢ+Q). The natural number

    Z = (f+K)(1+B) + Σ wᵢ (xᵢ+Q + B(yᵢ+Q))

has two digits below 2K+2Q·2¹⁰¹ < B. By distributivity both
scores are positive exactly when Z mod B and Z div B both exceed
K+Q Σ wᵢ. The guard checks are on the input magnitudes, independent
of the endpoint signs. The comparison tests arithmetic given the
columns. The columns must still be derived from the witness data
in the final certificate.

## Replay

The fixed [L0](radius_blocks0.json) and [L1](radius_blocks1.json)
witnesses use wider crossing brackets and reuse trial lengths across
brackets. For a fixed row the pair (t,f) fixes the random experiment,
so repeating it with a different dual weight costs no new exception.
Weights were fit on samples. The [integer check](radius_lift.py)
proves every sign on the full domain. Integer square roots suggest
debits. The checker verifies the product inequalities and the order
of the endpoint debits directly. No root accuracy lemma is needed. All columns
below exclude main and L2 trials.

| Quantity | Previous | L0 | L1 | Combined |
|---|---:|---:|---:|---:|
| Statements | 28 | 20 | 8 | 28 |
| Crossing cases | 1,265 | 375 | 128 | 503 |
| Trial occurrences | 5,408 | 1,545 | 698 | 2,243 |
| Distinct experiments charged | 2,099 | 485 | 157 | 642 |
| Accepted frequency intervals | 173,108 | 19,707 | 5,653 | 25,360 |

The second-derivative proof needed 44,338 intervals. The geometric
recurrence with a lower power needed 25,489 before sharing the early
secant and tightening the fee. The current 25,360 intervals use
2,222 distinct frequency cells, 7,464 distinct secant pairs including
the zero entries, and 154,325 secant uses. They require 57,242
distinct powers, down from 98,197. The zero shortcut handles 19,875
of these, leaving 37,367 exponentiations.

[Lean](RadiusAuxDotProof.lean) proves the packed comparison for every
encoded row. The 25,360 rows contain 416,966 terms, at most 30 per
row. The largest absolute constant, weight and absolute input took
134, 89 and 61 bits respectively. The diagnostic uses 5 bits for the
count, 169 for f+K, and 96+64+64 bits per term. The count and weight
widths imply the sum bound above.

The [table generator](radius_aux_kernel.py) checks the row counts
and collects the pairs with `python radius_aux_kernel.py`. The
[shared Lean build](RadiusPipeline.md#reproduce) checks the 3,075
entries, including the three prices at zero, once.

An alternative kept the signed coefficient of u through each trial
sum. For endpoint scores A,B and coefficient C this requires
(1−θ)A+θB+uC > 0. For positive A,B it suffices to check
A+B+C > 0 or (A+B+C)² < 4AB, by expanding in θ and 1−θ.
This used 22,813 intervals in the directed rounding pilot. It
requires three weighted sums per ordinary interval, including the
sum for C. The two-column version used fewer weighted sums overall
and is the one retained here.

Run the two [sparse replay commands](RadiusSparse.md#verification-and-cost)
to check the auxiliary rows in dependency order and then the main trees.
No new logarithmic bands or per-slot witnesses are needed.

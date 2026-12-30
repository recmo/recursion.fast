# Counting only the comparisons that cut dimension

Use the scalar deletion and coverage tables in [the rank test](RadiusPivot.md).
We can keep **all** comparisons in the conclusion. The sample has a family
of solutions containing its entire fixed-location coefficient space.
This gives a dimension bound even at singularities.

## Statement

Work over an algebraically closed extension. Use s multiply hit sites
and K anchored coefficients. The full incidence set consists of pairs
(Y,f) satisfying M(Y)f = 0. At the observed x the coefficient space
F = ker M(x) has dimension a₀ = K−d. We include all of F in this
definition, even the zero tuple. We require that F contains a separating
tuple, which holds by scalar projection.

Except with probability below 2⁻²⁸³, for each applicable scalar row
there is a sample as in the rank test with T ≥ K and an irreducible
component C of the full incidence set containing {x} × F such that

    (64−γ) Δ ≥ 64D + γ a₀,        Δ = dim C − a₀.              (1)

For deletion use γ = B from §2 of the rank test at the tested size.
For coverage use γ = log₂(t/3) − b/(m−k+1), with the actual sample
size t. This includes the smaller regions of §4. In both cases
0 ≤ γ < 64. For deletion r ≥ 1/t and r ≤ 1/2. For coverage,
T ≥ K implies t ≥ 7 since 3T ≤ Σ binom(cⱼ,2) ≤ binom(t,2)(k−1)
by pair agreement. The credit b/(m−k+1) is below one.

In particular the whole-domain scalar coverage rows give

| Layer | Marks | Coverage hypothesis | Previous dim W floor | New Δ floor |
|---|---:|---:|---:|---:|
| L0 | 45,000 | .761 at 1,180 | 139,240 | 160,901 |
| L1 | 3,180 | .761 at 5,690 | 68,280 | 82,207 |
| L2 | 230 | .796 at 36,500 | 35,405 | 44,418 |

These floors discard the positive γ a₀ term. The probability is for
this statement alone. If using the other tests simultaneously, add
their failure budgets.

**Consequences.** At every separating f in F, restrict coefficients
to any affine complement through f of the fixed-location kernel. This
imposes a₀ linear equations. Freeze any i locations at their observed
values. Successive hypersurface cuts through (x,f) leave a component
through it of dimension at least Δ−i. On the complement the coefficients
are rational functions of the locations near x by a nonzero d-row
minor. Separation and distinctness also persist on an open neighborhood.
Thus for i < Δ a positive-dimensional family of locations remains.
In particular Δ ≤ ρ ≤ dim W by [the isolation test](RadiusLocal.md).
The first inequality follows since a surviving positive-dimensional
component cannot have every centered variable nilpotent locally.

## Record one branch

Order sites and labels once. Compare to the smallest marked label at
each site, starting with the second smallest. Begin in affine space
of dimension K+s. Follow a branch through {x} × F. If a comparison
already holds identically on the current irreducible variety, skip it.
Otherwise cut and follow any irreducible component containing {x} × F.
One exists by irreducibility of the fiber. Each proper cut drops
dimension by one by the affine hypersurface dimension theorem.

The first comparison at each site is proper. That location is still
a free coordinate and the fiber contains a separating tuple, so the
difference is a nonzero polynomial in the fresh coordinate. Record
both labels for this comparison and only the new label for every
subsequent proper cut. The smallest label remains the reference.
If the resulting variety has dimension h, the record has exactly

    s + K−h comparisons,      2s + K−h hits.

It satisfies every original equation. It can be contained in a larger
component of the final incidence set, so a lower bound for h suffices.
Replay the record by branching over all proper cuts and discarding a
branch whenever its next recorded equation is identically zero there.
This recovers the chosen branch without knowing the omitted labels.
In particular we need no assertion that a subset of the equations
isolates the same solution.

## Count the grid vectors of a record

For a fixed record with cⱼ retained hits per site the summed mass of
its final branches is at most

    ∏ⱼ (1+(k−1)(cⱼ−1)).                                       (2)

Here mass is the sum of multidegree coefficients with one block of
K coefficients and s separate location blocks. The algebraic proof
below also gives two rules. Each nonempty branch has mass at least
one, and a proper cut fixing one location has summed mass at most
the parent's mass.

On a branch of dimension h, count grid vectors whose fiber contains
an affine space of dimension at least w, for any integer w ≥ 0.
The count is at most

    mass · Q^(h−w).

For h < w it is zero. When all locations are constant there is at most
one vector. Otherwise cut a nonconstant location at each of Q values.
For every counted vector its affine space survives in one component
of the appropriate cut, by irreducibility. Induct on dimension using
the two mass rules. This argument counts the large special fibers
directly, even when generic fibers are smaller.

For the record, h is known from the hit count. Call it bad if a replay
branch contains {x} times an affine space of dimension a₀ with

    64(h−a₀) < 64D + γ h.

Use the smallest nonnegative integer a₀ satisfying this inequality as
w. The preceding count and (2) give the probability bound

    2^(64D + γ h) ∏ⱼ ((1+(k−1)(cⱼ−1))/Q).

No union over ranks, dimensions or branches is needed. Failure of (1)
on the original sample supplies such a bad record by the branch
construction, since 64−γ is positive.

## Reuse the scalar estimates

Use the weighted sum of bad records from §§2–4 of the rank test with
the probability bound just obtained. Each summand still has expected
value at most its prior mass. Compared with equation (2) there, a
record gains Bh in log weight from omitting h hits and loses γh in
the probability bound. For deletion these cancel exactly.

For coverage, the lower bound on the number of identified slots becomes

    g' = (2s+K−h−t(k−1))/(m−k+1).

Use max(0,g') in allocating the weight to prefixes. Relative to the
earlier score this loses at most bh/(m−k+1), exactly covered by
(B−γ)h. Here B = log₂(t/3). The stopping rule uses the original hits,
so the same endpoint estimates and trial count apply. The three
integer floors use t ≥ t₀ and monotonicity of γ and D. Run
`python radius_pivot.py` for the directed rational checks.

## Adding labels to an observed sample

A stronger coverage assumption lets us test **every extension** of
one sample. In this section the initial list only needs t₁ distinct
labels. Require a uniform t₀-subset to hit at least cn sites twice
in expectation. For lists of size at least 2⁴⁴ it suffices to have
iid coverage at least c + .0001 as defined in
[the rank test](RadiusPivot.md). Constant frequencies m/n meet these
iid thresholds.

| Layer | t₀ | t₁ | c | Initial Δ above | Added labels up to | Extended Δ above |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 1,279 | 1,327 | .928 | 830,000 | 100 | 320,000 |
| L1 | 6,078 | 6,457 | .882 | 250,000 | 400 | 96,000 |
| L2 | 37,367 | 40,643 | .838 | 27,000 | 500 | 10,000 |

Except with probability below 2⁻³⁰² across these layers, there is
a sample of size t in [t₀,t₁] with T ≥ K and the initial bound.
Keep all comparisons on its s multiply hit sites. Add any labels up
to the indicated number and impose their marked equalities there.
Even additional hits by old labels are allowed. The extended bound
holds whenever the enlarged system admits a separating realization
at the observed locations. In particular it holds for any such group
from the original list. The component may depend on the added labels.
Both bounds subtract the entire fixed-location kernel of the system
being tested. They count freedom in the positions even if some new
labels have fewer than k marks there.

We can also keep comparisons on b newly multiply hit sites. Then
the extended Δ bound **increases by b/2**. If those b positions
must stay fixed, the guaranteed dimension of the remaining location
family instead decreases from the table bound by at most b/2.
This follows by the linear cuts and coefficient slice in the
consequences above. In particular a positive remaining bound lets
old sites move while satisfying the added comparisons.

### One inequality for all masks

For u labels with 4 ≤ u ≤ 2¹⁶, put

    Kᵤ = (u−1)k,    A = log₂(36Q/(41.2 k u²)),    B = log₂(u/3).

With the same exception as in this section, every realizable mask
on s sites with at least two hits each has a component through the
whole fiber satisfying

    (64−B) Δ ≥ A s − B Kᵤ − n log₂ 5 − 320 + B a₀.             (3)

No stopping condition or bound on individual mark counts is needed
for (3). To see this, give a record the product prior from §4 of the
rank test with empty mass 1/5. Each specific set of c′ ≥ 2 retained
hits has mass (4/5)(c′−1)(3/u)ᶜ′/41.2. For a record of dimension h,
failure requires a replay branch with a fixed-location affine space
of dimension a₀ satisfying

    64(h−a₀) < A s − B(Kᵤ−h) − n log₂ 5 − 320.

As in the grid count use the least such nonnegative a₀. Multiplying
the record mass bound (2) by the grid factor and dividing by Qˢ
bounds the probability by 2⁻³²⁰ times its prior. Indeed the record
has 2s+Kᵤ−h hits and 1+(k−1)(c′−1) ≤ k(c′−1). Sum over records
and then over the fewer than 2¹⁸ layer and size choices. Here the
loss for adding labels is entirely in u. There is no separate
charge for their identities or for the choice of the initial sample.

### Choosing the sample

Some t₀ distinct labels hit at least cn sites twice by averaging.
For the iid sufficient condition, repeated labels have probability
at most binom(t₀,2) 2⁻⁴⁴ < .0001. Discarding all outcomes with a
repeat costs less than .0001 n in expected coverage. Conditioning
on distinctness gives the uniform subset after forgetting order.

Continue in any order until T ≥ K, which happens by t₁ since
the sum of the union and the multiply hit count is at most 2n.
Write w = m−k. At t = t₀ use s ≥ cn. For t > t₀ the preceding
prefix had T < K, so s ≥ (t−1)w+k−n.

Apply (3) at u = t and u = t plus the full allowance, padding with
unused labels if needed. Padding adds the same free coefficient
dimension to the component and the fiber. For a target dimension D,
the score A s − B Kᵤ − n log₂ 5 − 320 − (64−B)D is positive by
two endpoint checks. Indeed use s = (t−1)w+k−n for late sizes.
Then the only nonlinear term is −(2s+Kᵤ−D) log₂ u with positive
slope and negative intercept in the affine factor, giving concavity.
At t₀ the affine site bound is at least cn. The checker verifies
A ≥ (64−B)/2 up to the largest padded size, giving the bonus for
new sites.

## Algebra behind the mass rules

Here is a version of the [multidegree argument](notes/RadiusMultidegree.md)
using only polynomial spaces and monomial counts after the dimension
theorem. It avoids intersection multiplicities. Write N = (K,1,…,1).
Homogenize each block with one extra variable. For an affine irreducible
variety use the multihomogeneous ideal of forms vanishing after setting
the extra variables to one. The quotient embeds in its affine coordinate
ring with independent block markers, by sending each variable to its
affine value times the corresponding marker. In particular it is a
domain.

For large block degrees z the dimension of the graded piece is a
polynomial. This holds also for any quotient of nested homogeneous
ideals. Indeed its dimension is the difference of the counts of
monomials in the two initial ideals by elimination within each degree.
Partition each exponent into the individual values below a common
threshold exceeding all minimal generator exponents, and a tail
above or equal to that threshold. Membership is constant on each box.
A contributing box with lᵢ free exponents in block i has lᵢ ≥ 1
for every block and contributes a product of shifted binomials with
leading term ∏ zᵢ^(lᵢ−1)/(lᵢ−1)!. Thus top coefficients in factorial
normalization are nonnegative integers.

For the variety quotient the total polynomial degree equals its
dimension h. On the diagonal this counts affine functions of block
degrees at most z, between the ordinary filtrations at z and (s+1)z.
Their growth is of order z^h. For a direct proof take a transcendence
basis of h coordinate functions. Its monomials give the lower bound.
In the finite function field extension over that basis, multiplication
by each coordinate is a fixed matrix of rational functions. Clear a
common denominator to power z for products of length at most z.
The resulting entries have degree O(z) in the basis, giving the upper
bound. Positivity prevents cancellation on the diagonal.

Encode the top part Σ dᵦ zᵝ/β! by Σ dᵦ H^(N−β), discarding powers
Hᵢ^(Nᵢ+1). The ambient space has polynomial 1. A proper cut of block
degrees e multiplies this bound by Σ eᵢHᵢ. Indeed multiplication by
the form is injective, so the quotient has Hilbert polynomial given
by subtraction at z and z−e. The degree h−1 part is the directional
derivative. It dominates the sum for the components coefficientwise.
To see this, for each affine component choose a homogeneous form
vanishing on the others but nonzero on it, using a product of
separating polynomials and homogenizing. In the coordinate ring of
the union their generated ideals are independent copies of the
component rings with degree shifts. The union ring is a quotient
of the cut ring. Both discarded pieces have nonnegative leading
coefficients by the nested ideal argument above, and degree shifts
do not affect the top part. All affine components have dimension
h−1 by the hypersurface theorem.

Finally a location cut multiplies by Hⱼ and a comparison by
H₀+(k−1)Hⱼ. Set H₀ to one after multiplication, bounding above by
ignoring the truncation in H₀. Since Hⱼ² = 0, the cⱼ−1 comparisons
cost at most 1+(cⱼ−1)(k−1)Hⱼ. Summing coefficients gives (2).

For formalization the branch count only needs the two mass rules
and the comparison product bound. The polynomial proof supplies them
independently of the sampling argument. The remaining list problem
is to preclude families of this dimension at the stated frequencies
and to cover lists outside those hypotheses.

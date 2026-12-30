# A dimension budget for a whole slot

This is the finite-sum form of [§1](Radius.md#1-charge-rank-only-when-a-location-is-fresh).
A state of dimension u has budget ρᵘ, with ρ = Q/W ≥ 1. This one
quantity handles the initial equations, the subsequent fresh tests and
the transition to the next slot.

## Conditioning by overwriting coordinates

Write S for the previously exposed sites and p for their values.
For a full assignment x, let paste(S,p,x) agree with p on S and
with x elsewhere. For nonnegative payoff f and N = Qⁿ define

    Under(S,p,c,f)  iff  Σ_x f(paste(S,p,x)) ≤ N c.

Every completion appears with the same multiplicity Q^|S|. For
i outside S, exchange xᵢ with an independent symbol z. This is an
involution on the product of the assignment space with the field.
After summing, it gives

    Q Σ_x f(paste(S,p,x))
      = Σ_z Σ_x f(paste(S∪{i},p[i:=z],x)).

Consequently, if the child budgets are c(z), a factor h is affordable
whenever h Σ_z c(z) ≤ Q c. The same identity lets us reveal several
coordinates without a factor if the budget is uniform over their
values. Weighted mixtures of children preserve a common budget when
the nonnegative weights sum to at most one and depend only on the
exposed values. [RadiusExposure.lean](RadiusExposure.lean) and
[RadiusTrial.lean](RadiusTrial.lean) prove these rules.

## Rank charges without a Vandermonde lemma

Write u for the old dimension. A new vector consists of an old
assignment and one degree-below-k polynomial. After the initial
equations at I, write v for the new dimension. To encode a solution,
record the old assignment and divide out the known evaluations in
a fixed order. The residual polynomial is determined by its first
s = (k−|I|)₊ coefficients. When |I| ≥ k it must be zero.
The resulting injection proves Qᵛ ≤ Q^(u+s). In particular

    ρ^((u−v)₊) ρᵛ / ρˢ ≤ ρᵘ.

The same [division lemma](RadiusDivide.lean) proves that a nonzero
polynomial of degree below k cannot have k distinct roots. At a
fresh test, choose a scalar solution with nonzero polynomial
difference before seeing the draw. At every nonroot the solution
space strictly shrinks. [RadiusFresh.lean](RadiusFresh.lean) bounds
the sum of the next budgets by (k+W) times the current budget.
The test factor is Q/(k+W).

[RadiusScalar.lean](RadiusScalar.lean) represents the tuple of
coefficients as vectors in any base-field vector space. Evaluation
commutes with every linear functional. A nonzero difference of two
coefficients admits a functional nonzero there. Keeping **all**
projections of the witness feasible therefore suffices for every
future separation test.

## One sampler in both bounds

Let E be the exposed sites and D the ordered list of new second hits.
For each set J of sampled late equations put the first
min(|D|,(k−|J|)₊) members of D into I together with J. Skip tests on
this prefix, then test the rest in order. The continuation takes the
resulting solution space as input. Aborting when the locations in I
repeat is sufficient. Missed collisions elsewhere can only leave
additional nonnegative terms in the upper bound. On a marked witness
the locations in E and D are distinct.

[RadiusDraw.lean](RadiusDraw.lean) collects the probabilities of
different draws giving the same set J. [RadiusLaw.lean](RadiusLaw.lean)
constructs the ordinary, completion and shortened masks and proves
that their combined weights depend only on values in E. In particular
the polynomial pool for a subset of E and its recomputed matches
are unchanged if all values outside E change.

[RadiusRun.lean](RadiusRun.lean) proves the upper and lower bounds for
a fixed J. [RadiusStage.lean](RadiusStage.lean) sums the upper bound
using the weight budget. [RadiusRetain.lean](RadiusRetain.lean)
bounds the same weighted sum from below by retaining the successful
paths of the [shortening proof](RadiusShorten.md#counting-paths).
[RadiusMarked.lean](RadiusMarked.lean) checks that those paths carry
the required dimension reward and keep the projected assignments.

Let H denote the eligible hits, L = |H|, d = |D|, B = min(k,L),
A = min(k,L+d), and m₀ = oᴮ/(1+o)^|E| for the late mask odds o.
Suppose the continuation is nonnegative and pays at least C on
every space keeping all projections of the witness. Set

    Y = ρ^(−(k−A)) (Q/(k+W))^(d+B−A) C.

With U = 2²⁴, scaled slope b = Uβ and loss D₀, the
[slot theorem](RadiusSlot.lean) gives this lower bound on payoff Z,

    2^(b(L−B)) (m₀ Y)^U ≤ (128 Z)^U 2^(U D₀ [L≥k]).

For L below k this follows from retaining H in the ordinary mask.
For L at least k the bound uses the certified shortening inequality.
Charge D₀ B/k instead of D₀ [L≥k]. The factor 128 gives exactly
the seven bits charged per paid slot.

## Formal scope

The generated `all_slot` proofs give both inequalities for each
of the 11,693 groups. The upper bound assumes a budget for each
continuation. The lower bound assumes the marked data, auxiliary
list bounds, E of size at most 12,582,912, and the continuation
lower bound. It also requires |H| at most the layer's mark count.

For the first-pair law, each site chooses either nothing or a
second-hit slot and one earlier slot. [RadiusTrial.lean](RadiusTrial.lean)
checks normalization, the product over sites, Markov at 2²⁸⁰ and
the finite union bound. The high-scoring first-pair pattern in
Markov's argument is allowed to depend on the entire draw.

## From slots to a trial

[RadiusRounds.lean](RadiusRounds.lean) starts with the zero-dimensional
space. For a fixed schedule it computes the payoff recursively. Each
continuation uses the surviving subspace as its new assignment space.
At a first hit it stores the new polynomial projection. Everywhere
else it restricts the old projection to this subspace. Induction on
the remaining schedule proves the upper bound for every history.

For the other direction, a [trace](RadiusTrace.lean) records a vector
polynomial per slot, the earlier labels, eligible hits and a claimed
payoff per suffix. The empty suffix claims one. At each step require
the displayed slot inequality with Z replaced by the current claim
and C by the next claim. This condition involves only the marks,
prices and claims. It does not evaluate the random experiment.

The invariant is that each scalar projection of the vector labels
has a lift to the current assignment space. On every retained path
the old lift paired with the projected new polynomial belongs to the
surviving subspace. Restricting the projections as above restores
the invariant. By induction the next claim is paid on every such
path, so the slot inequality and monotonicity of the U-th power
give the current claim. The zero lift starts the induction.

The theorem `counted` assumes a valid schedule for each pattern.
For each bad assignment it requires one trace with initial claim
times pattern weight at least 2²⁸⁰. It concludes that the number
of bad assignments times 2²⁸⁰ is at most the number of assignments.

## Constructing a trace from marks

Erase repeat marks as in [the deletion argument](RadiusDeletion.md).
Subtract the first polynomial from every slot, including empty slots.
For each site with at least two marks use the slots of its first
two marks as its pattern entry. Leave the other sites empty.
The schedule is determined by the pattern alone. In round i, for
slot i+1, the fresh list consists of sites whose second mark is
there, in fixed site order. Store the new projection at sites whose
first mark is there. Sites first marked in slot one already have the
correct zero projection. The fresh lists are disjoint, including for
patterns that never arise from the labels.

For a direct construction, number slots from zero and write Tᵣ(i,j)
when slot i marks j after exactly r earlier hits. Appending a slot
preserves Tᵣ at all earlier indices. At a fixed site, Tᵣ occurs once
if the final count exceeds r and never otherwise. This follows by
induction since the count increases by zero or one, and the new
index qualifies only at count r. At T₁ the earlier count was one,
so the unique T₀ index is strictly smaller. Publish just this ordered
pair when T₁ exists. For singleton sites the T₀ event stays private.
The stored polynomial only needs to be correct at sites that have
a public pair and at least one mark so far.

At the start of the round the exposed set E is exactly the sites
with two earlier marks. Take H to be the intersection of E with
the current marks. On H and the fresh list, the stored label and
the current label agree by the common table. Distinct labels give
the required polynomial inequality at every fresh site. The bound
on |H| follows from the mark count. Injectivity is needed only on
the marked support. The auxiliary list bounds must hold on E.

For the suffix beginning at i use the product of the following
factors from i to the last round, with empty product one. Here Mᵢ
is the size of E, oᵢ = rᵢ/(1−rᵢ), and βᵢ = bᵢ/U.

    (1−rᵢ)^Mᵢ oᵢ^Bᵢ ρ^(Aᵢ−k) (Q/(k+W))^(dᵢ+Bᵢ−Aᵢ)
      · 2^(βᵢ(Lᵢ−Bᵢ) − Dᵢ[Lᵢ≥k] − 7).

Substitution makes the single-step affordability inequality an
equality. With pattern weight eⁿ ∏ᵢ(qᵢ/e)^dᵢ, its initial log
payoff is at least the score in [§3](Radius.md#3-from-distinct-samples-to-independent-samples).
The [price calculation](RadiusQuote.lean) uses [Lᵢ≥k] ≤ Bᵢ/k.
The [prefix calculation](RadiusPrefix.lean) below handles the suffix.

## Separating the marks from the arithmetic

A prefix certificate takes an arbitrary continuation. Given a trace
for the continuation with initial amount y, prepend the prefix and
obtain a trace for the whole experiment. The only state passed to
the continuation is the current exposed set and the stored polynomial
at each site. Thus induction may remove the *last* slot of a prefix,
even though the experiment runs forward.

Keep the arithmetic in a separate list of claims. For a current set
S and the earlier hit counts h, its three inputs are

    M = #{j : hⱼ ≥ 2},  L = #{j ∈ S : hⱼ ≥ 2},  d = #{j ∈ S : hⱼ = 1}.

These counts determine the affordability test completely. Listing
slots newest first, start with the terminal amount one and apply
each test to get the next amount. The oldest slot costs nothing.
This lets the price calculation ignore both the identities of the
labels and the order used to enumerate fresh sites.

## A prefix potential for the suffix price

There is no need to exchange two triangular sums in Lean. Let σᵢ
be the sum of the directed lower bounds on log₂(1−r) strictly after
slot i, with σ at the last slot zero. Thus σᵢ₋₁ = σᵢ + missᵢ.
For a prefix ending at i with M exposed sites, subtract Mσᵢ from
its score. On adding the next slot with d second hits, the potential
contributes

    Mσᵢ − (M+d)σᵢ₊₁ = M missᵢ₊₁ − dσᵢ₊₁.

The second term cancels the suffix inside the pair price. The first
pays for the mask denominator on exactly the earlier exposed sites.
Both boundary terms vanish, since initially M = 0 and finally σ = 0.
The pattern mass also updates locally, multiplying by (q/e)^d. Its
initial value is eⁿ, counting a site as empty until its second hit.

For the numeric test let o be the odds and let b(z) = log₂ z.
Write B = min(k,L), A = min(k,L+d). The exact increment in the
logarithm of the claim, excluding the pattern weight, is

    B b(o) − M b(1+o) − (k−A)b(ρ) + (d+B−A)b(Q/(k+W))
      + β(L−B) − D[L≥k] − 7.

Multiply the tail claim by two raised to this increment. Taking
logs of the positive sides of the test proves equality, even when
the increment is negative.

## The checked conclusion

[RadiusExperiment.lean](RadiusExperiment.lean) fixes the probabilities,
prices and slot terms before the draw. Its exception set depends only
on the trial and the site assignments. It contains every assignment
where any pattern times its experiment payoff reaches 2²⁸⁰. The
theorem `Protocol.union_bound` bounds the union for a list of trials,
including repeats. Outside the union, `Protocol.score_mean` applies
to every eligible marked list and maximizing law. The proof uses
[the pattern](RadiusPattern.lean), [schedule](RadiusSchedule.lean),
[stored labels](RadiusStored.lean), [trace](RadiusAssemble.lean) and
[pattern mass](RadiusPairMass.lean). The auxiliary bounds on the full
site set restrict to each exposed subset by monotonicity.

[The catalogs](RadiusProtocols.lean.in) instantiate the parameters
for both main trees. The exception set is independent of the auxiliary
bounds, the collision bound and the remaining weighted mean comparison.

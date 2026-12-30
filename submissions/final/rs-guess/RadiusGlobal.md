# A global frequency test and its cost

For the [main rows](RadiusChecks.md#main-rows), a single finite average
can replace all frequency intervals. The test below is sufficient and
eventually succeeds for any strictly positive continuous leaf on the
closed domain. Its direct implementation would be more expensive than
[the endpoint proof](RadiusChords.md). Keep that proof for the current
bounds. No new agreement parameters are certified here.

## One average for the whole leaf

Let X(y) collect all site inputs before clipping. Include each signed
constraint as its own coordinate, the one-hit masses, both tails and
both variance terms. Write the leaf score as Φ(X). This function is
concave on the **whole vector space**. Indeed the only nonlinear
operation is subtracting a nonnegative multiple of

    max(0, u−z−λ·C, z−u−ρ·C)².

The maximum is nonnegative and convex, and squaring preserves that
order and convexity. All remaining operations are affine or nonnegative
sums. In particular a negative pair price is harmless. This argument
does not require the inputs to be probabilities.

Choose N and vectors V₀,…,V_N. Write

    wⱼ = binom(N,j) yʲ (1−y)^(N−j).

Suppose Σ wⱼ Vⱼ gives the true inputs, or bounds them in the direction
that lowers the score. Duplicate an input if opposite signs need
different bounds. Then

    Φ(X(y)) ≥ Φ(Σ wⱼ Vⱼ) ≥ Σ wⱼ Φ(Vⱼ) ≥ minⱼ Φ(Vⱼ).

The weights sum to one by the binomial theorem. Thus positivity of a
single vector of numbers proves positivity everywhere, including at the
endpoints. There is no subdivision, root isolation or choice of a
common active branch. The index j counts successes in an auxiliary
binomial experiment. It does not designate a frequency interval.

### Exact polynomial inputs

Put x = 1−y. Replace each monomial yʳ xˢ of degree at most N by

    (j)ᵣ (N−j)ₛ / (N)ᵣ₊ₛ,

where parentheses denote falling factorials. Conditional on j successes
in N independent draws, this is the probability of a specified pattern
on r+s positions. Equivalently, multiply by wⱼ and cancel factorials
before summing. The formula includes impossible patterns with value
zero. Apply it linearly to

    dᵢ = i y x^(i−1),   u₁ = 1−xⁱ,   u₂ = u₁−dᵢ,
    v₁ = u₁ y x^(i−1),  v₂ = u₂ y x^(i−2)(1+(i−1)y)  for i ≥ 2.

Use v₁ = y² and v₂ = 0 for i = 1. These polynomial extensions bound
the prescribed zero variances at y = 1. Expand products before applying
the rule. Multiplying two coefficient entries would generally be wrong.

### Remaining inputs and completeness of the test

Set ε = 10⁻¹⁰. Use max(y,ε) in the log with the existing band allowance.
For the support constraint replace p/y by p/max(y,ε), a lower bound.
This replacement is safe for the current trees since the support price
is nonnegative and support does not enter the slot corrections. On the
first accepted interval [0,h] the old proof used just p/h with h ≥ ε.
Consequently the existing strict margins also hold for this continuous
extension. This observation establishes existence, without producing
a new independent replay.

For any L-Lipschitz input f use the two entries

    f(j/N) ± L/(2√N).

Indeed E|j/N−y| ≤ √(y(1−y)/N) ≤ 1/(2√N). Take N square for rational
offsets. Valid L for the reciprocal, log and tilt are respectively
p/ε², 2/ε and 8, by differentiation on the smooth pieces
(T ≤ .389 and |1−3y| ≤ 2). The node values can use directed rational
bounds. For a sharper one-sided support entry use p(N+1)/(j+1)
when convenient. Its mean is p(1−x^(N+1))/y by the binomial theorem.
Use the capped construction for the convergence argument.

For fixed r+s the falling-factorial entry differs from the monomial
at j/N by at most binom(r+s,2)/N. Couple draws with and without
replacement until the first repeated index. Hence every input converges
uniformly at the nodes, taking the rational rounding error to zero.
Continuity of Φ on a bounded box and compactness now prove eventual
success if the extended score has positive minimum. The crude Lipschitz
constants alone make this existence proof unsuitable for replay.

## Why an exact common average is expensive

There is a basis-independent obstruction. Suppose one leaf has a trial
of length I+1 and we represent all its one-hit tails exactly as linear
combinations of R common weight functions. Their span contains 1 and
1−xⁱ for 1 ≤ i ≤ I, so **R ≥ I+1**. This uses only polynomial
independence and normalization of the weights.

If both variance inputs are also represented exactly for every slot,
then **R ≥ 2I+1**. The first variance has degree 2i with leading
coefficient one in x. For i ≥ 2 the second minus (i−1)² times the
first has degree 2i−1 with leading coefficient −2i(i−1). This follows
by expanding the two formulas above. Together with 1, u₁ at i = 1
and v₁ at i = 1 these give every degree through 2I. Independence
on the open interval suffices.

For each leaf take I to be the largest trial length minus one, or
zero for an empty leaf. Summing these dimensions gives the following
counts for a direct test of every coefficient at every leaf.

| Layer | Leaves | Tails alone | Full tails and variances | Current accepted endpoint sums |
|---|---:|---:|---:|---:|
| L0 | 559 | 691,721 | 1,382,883 | 98,666 |
| L1 | 318 | 1,377,869 | 2,755,420 | 63,916 |

To reproduce, read [L0](radius_partition.jsonl.gz) and
[L1](radius_rungs.jsonl.gz) as gzipped JSON lines. On each line descend
the third field, adding the two children of each four-field node.
At a leaf [dual,terms] take the maximum of 1 and the second field of
each term. Add this maximum to the third column and twice the maximum
minus one to the fourth. These are counts of leaf and coefficient
pairs. Shared inputs can still be cached. The dimension argument does
not bound the cost of proving many signs together, approximating the
inputs, or representing only the final aggregate.

## What a modest agreement loss buys

An independent necessary test applies even to redesigned trees using
the same score. Consider the scalar law concentrated at y = p = m/n.
It satisfies the site constraints. Follow its band and cuts. All dual
constraints there are nonpositive. This is a test of the proof method,
with no assertion that a list realizes this law.

At that point each clipping estimate is at most u. Indeed J ≥ u²
because the corrections have nonpositive arguments, and the conditional
minorants are at most the identity. For the second moment use
M ≥ (u−a)². Hence replacing A by all nonfirst hits and B by all late
hits gives an upper bound since the clipping prices are positive.
The β terms then cancel and the nonpositive shortening debit can be
dropped. The rank reward is at most P per nonfirst hit, since F ≤ P.

For clarity, model one site by t independent Bernoulli-p bits. Its
pattern is empty for zero or one hit, and otherwise records the full
string. The remaining log terms in §3 of [the paper](Radius.md) are
exactly the expected log probability assigned by the trial to this
pattern, multiplied by n. The first pair pays its assigned qᵢ, then
each later bit pays rⱼ or 1−rⱼ. Empty patterns pay e. This accounting
also follows from p times the conditional hit counts in each slot.
The expected log probability cannot exceed that under the true
pattern law, by ln z ≤ z−1. For a nonempty pattern with h hits its
true probability is at most pʰ. Thus the log cost per site is at least
c times the expected number of hits in nonempty patterns, for any
integer c with 2ᶜ m ≤ n.

Put x = 1−p. The expected number of nonfirst hits is tp−1+xᵗ,
and the expected hits in nonempty patterns are tp(1−x^(t−1)).
Since P ≤ 63, a positive trial requires

    63 [tp−1+xᵗ−(t−1)k/n] > c tp(1−x^(t−1)).

Indeed the bracket must first be positive. Fees, collision debits
and the 280-bit margin only strengthen the requirement. At least one
trial must pass it on the chosen leaf. The left minus right vanishes
at t = 1 and its forward second difference at t ≥ 1 is

    p² x^(t−1) [(63−2c)x + ctp] > 0.

So two adjacent integer signs certify the first possible t in each
row. The numbers below are necessary lengths, with no sufficiency claim.

| Layer | Required marks m | c | First possible t |
|---|---:|---:|---:|
| L0 | 64,000 | 7 | 286 |
| L0 | 67,200 (+5%) | 7 | 253 |
| L0 | 70,400 (+10%) | 7 | 226 |
| L1 | 5,600 | 10 | 1,131 |
| L1 | 5,880 (+5%) | 10 | 1,011 |
| L1 | 6,160 (+10%) | 9 | 867 |

Use n,k from the main theorem. For an integer-only check evaluate
the following at the displayed t and its predecessor. The signs are
respectively positive and nonpositive.

    [63(tm−n−(t−1)k)−ctm] n^(t−1)
      + [63(n−m)+ctm] (n−m)^(t−1).

The bound forces one long trial per layer. It does not force the
current number of leaves. [Summing consecutive slots](RadiusGroups.md)
handles the corrected clipping terms exactly at each affine endpoint.
It still uses the individual tails in shared prefix tables. Eliminating
those tables would require control of the aggregate as a function of y.

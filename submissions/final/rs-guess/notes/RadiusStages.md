# Revealing a site on its second hit

At the [RadiusMiddle](RadiusMiddle.md) L0 threshold for 14 draws,
sequential exposure improves the two-class test of
[RadiusPriority](RadiusPriority.md). A slot with many **second**
hits consumes some of the coefficient freedom before we test pairs
on the remaining sites. Counting that consumption allows different
degree bounds at different slots. The argument below works over
arbitrary characteristic.

## A necessary condition at 66,930 marks

Draw n = 12,582,912 independent uniform points from a set of 2⁶⁴
distinct field elements. Consider more than 2⁷⁷ distinct polynomial
tuples of degree below k = 24,838 marking m = 66,930 agreements each
with one table. Require distinct points on the union of the marks.
The list, marks and table can depend on the draws.

Use any maximizing law from [RadiusSpectral](RadiusSpectral.md)
with η = .115 and N = 2²³. Its atoms are at most 1/N and it satisfies
the spectral inequality there since log₂(nk/m²) < 54η. Write y_j
for its probability of marking site j. Take **any** set P of sites
with y_j ≥ p, and let C count a sampled label's marks in P. Define

    D(y) = min(y, (.0013−y)₊ + (y−.0016)₊).

Except on one event of probability at most 2⁻²⁸⁰, all rows require

    E (C−H)₊ + 4.4 E (L−C)₊ + Σ_{j outside P} D(y_j)
      + .04 Σ_{j in P} (y_j−.034)₊  >  budget.

| p | L | H | Budget | Bits before spending the budget |
|---:|---:|---:|---:|---:|
| .0310 | 21,000 | 51,600 | 123 | 1,415,430 |
| .0305 | 21,000 | 51,600 | 62 | 720,995 |
| .0300 | 21,000 | 51,500 | 84 | 962,181 |
| .0280 | 21,000 | 51,000 | 226 | 2,592,863 |
| .0250 | 21,000 | 50,000 | 551 | 6,312,051 |
| .0200 | 22,000 | 48,000 | 965 | 11,057,140 |

For example, the first row excludes a law with 51,536 marks per
label on sites of frequency .031 to .034, all remaining positive
frequencies between .0013 and .0016. This is roughly 77% of marks
in the first class. At .0312 the applicable rows of RadiusPriority
stop at H = 47,000. The new statement requires the spectral law.
A 77% **mean** alone does not control either tail of C.

## A sequential probability bound for fixed masks

Use t ordered slots and K = (t−1)k. Give each occupied site either
an inside mask of at least two slots or an outside pair. Use the
separating scalar projection of [RadiusDimension](RadiusDimension.md)
and subtract the first polynomial. Index slots after the first by
the number i = 1,…,t−1 of earlier slots. In slot i let s_i count
inside second hits and b_i inside third or later hits. Require b_i ≤ k.
Put a_i = min(k,b_i+s_i). Let z be the number of outside pairs.

For integers 2 ≤ W < Q−k with Q = 2⁶⁴ take

    F(W) = log₂(Q/(k+W)),    P(W) = log₂(Q/W),

rounding F down and P up to multiples of 2⁻²⁴. Use W_i in slot i
and W_* ≤ min W_i for the outside pairs. Subscripts on F and P
denote these choices. The probability of a separating realization
with distinct occupied points is at most 2^(−J), where

    J = Σ_i [F_i s_i + P_i b_i + (P_*−P_i) a_i]
        + F_* z − P_* K − t log₂(nt+1).

Here is the conditional count. Keep the linear space of coefficients
satisfying the equations exposed so far. Add k free coefficients for
the next slot. Each late hit equates a new value at an already
exposed location with a previous value. Together these equations
remove exactly b_i dimensions by Vandermonde interpolation on the
new coefficients. Reveal the s_i fresh locations of second hits
and impose their pair equations. Write r_i for the resulting drop
in dimension. Restricting to variations in the new coefficients
that vanish on the b_i known sites gives

    r_i ≥ min(k−b_i,s_i) = a_i−b_i.

Reveal the outside pairs in a final batch of rank r_*. Thus
Σ_i (b_i+r_i) + r_* ≤ K. Locations are only revealed once. All
equations at a multiply occupied site compare against its first hit.

Conditional on the exposed locations, a batch of s new pair equations
of rank r that admits a separating solution has probability at most

    (Q/W)^r ((k+W)/Q)^s.

Indeed parameterize the current linear space by free variables. For
each possible grid of rank r take a generic affine r-dimensional
slice meeting its kernel in a single separating point. One slice
works for all the finitely many admissible grids, since each
requirement is nonempty open. Apply the degree and isolated-grid
argument of [RadiusBasis](RadiusBasis.md) in the slice variables
and s locations. The W-power substitution gives Wʳ isolated lifts
per grid, the degree sum is at most (k+W)^s and the components
through the lifts have dimension at most r, as the locations are
algebraic over the variables there. This uses separation only for
the pairs in the batch. Histories that fail any required separation
or distinctness test can be discarded.

Consequently the conditional expectation of the success indicator
times 2^(Fs−Pr) is at most s+1 by summing ranks. Multiply these
bounds by iterated conditioning, paying at most nt+1 per batch.
On success the total rank cost is at most

    P_* K − Σ_i [P_* b_i + (P_*−P_i)(a_i−b_i)].

This proves the claim. In particular, even if the second hits impose
no restrictions on earlier coefficients, rank spent on the current
polynomial is unavailable to the outside pairs.

## Counting descriptions

Use t = 1,250 and W_* = 1,600. The inside schedule lists inclusive
upper endpoints for i.

| i through | 10 | 20 | 30 | 40 | 50 | 60 | 75 | 95 | 1,249 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| W_i | 200000 | 110000 | 49000 | 22000 | 12000 | 7000 | 4300 | 3000 | 2200 |

Independently per site allocate .413 to empty, .131 to an inside
Bernoulli(.016) mask and .456 to a uniform outside pair. Discard
invalid descriptions. The prior-weighted sum of 2^J over realized
descriptions has expectation at most one. Every row uses this same
sum. For sites in P keep the first two hits if present and clip the
late hits in each slot to k. The values b_i and a_i are exactly
the clipped counts on the original marks with at least two and at
least one predecessor respectively. Keeping any b_i of the late hits
does not change them. Outside P use any pair of hits.

Write R = log₂(16/984), β = log₂ binom(H,k)/(H−k), rounded down.
By the multiplicity proof in RadiusPriority the log of the sum
dominates the following score on every distinct sample. Here A is
the number of inside hits on sites hit at least twice before clipping,
and c_j is the raw occupancy.

    Σ_i [(P_i+R−β)b_i + (P_*−P_i)a_i + e_i s_i]
      + β A − β Σ_slots (C−H)₊
      + Σ_{j outside P, c_j≥2} [f + log₂ binom(c_j,2)]
      + n log₂(.413) − P_* K − t log₂(nt+1),

    e_i = F_i + log₂(131/413) + t log₂(.984) + 2R − 2β,
    f = F_* + log₂(456/(413 binom(t,2))).

Round additive rewards down and costs up. First sample independently.
Repair repeats by replacing duplicate labels with unused labels with
empty masks. Removing one hit can decrease each of the two sums of
clipped counts by at most one, since a subsequent hit can move from
third to second or second to first. More precisely each threshold
loses at most one qualifying hit, either the removed hit or the
promoted one. The two coefficients are each below 52 bits. On an
inside site e_i is nondecreasing, so the second-hit term loses at
most 4 bits. A drops by at most two and β < 3. On an outside site
the entire bracket is below 60. Thus deducting 160m binom(t,2)/N
bits suffices. Empty masks on a slot cause no problem since the
polynomial labels are still distinct.

## Computing the expectation

For the outside bracket averaged at frequency y the checker proves
a lower bound 11449(y−D(y)). It uses the binomial tail sum through
occupancy 18 from RadiusPriority, taking left endpoint tails and
right endpoint linear rewards in steps of 10⁻⁶ from .00065 to .0016.
Below this range the bound is zero, above it use monotonicity.

For an inside site let u_i(y) = Pr[Bin(i,y) ≥ 2]. The expected
second-hit reward is

    e_last u_t(y) − Σ_changes (e_next−e_prev) u_{i+1}(y),

where i is the last index before a change. For p ≤ y ≤ .034,
bound the positive term at p and the subtractions at .034. Dividing
by .034 gives a lower reward per mark g between 0 and 90. For
y > .034 use g y − 400(y−.034)₊. Indeed y u_i'(y) is twice the
probability of exactly two hits, and the total increase in e is
at most 5. Thus the downward slope is at most 10/.034 and the
additional 90 covers the linear term.

Condition on a current label and choose h ≤ C of its inside sites.
Thin earlier hits independently to marginal p as in RadiusPriority.
For one earlier label the covariance matrix of the thinned indicators
is at most (ηm+1)p I in positive semidefinite order. The conditional
means have variance in direction v bounded by
ηm Σ_j y_j (p v_j/y_j)² ≤ ηmp ‖v‖² by the spectral inequality.
Independent thinning contributes at most p ‖v‖². Hence the correlation
matrix is bounded by 8100 I. The same holds for every positive
entrywise power by the Schur product argument of RadiusSpectral.
Expand the indicator of at least one or at least two hits across
i earlier draws in products of standardized indicators. Equal
marginals make its coefficients the same at every chosen site.
Different subsets of draws are orthogonal. If u is the corresponding
binomial tail, the count has variance at most 8100 h u(1−u).

Use h u for h ≤ k, and otherwise bound its clipped expectation by

    max(k u, (h u+k−√((h u−k)²+8100 h u(1−u)))/2).

These follow from the chord and absolute deviation arguments in
RadiusPriority. Let B(h) sum these bounds with the two slot coefficients.
The remaining per-label terms, before the site penalties, are at least

    11449 m − loss C − β t (C−H)₊,
    loss = 11449 − g − β t (1−(1−p)^(t−1)).

Use h = C up to k. The combined slope there is positive and at most
50,000. On [k,H] use interval left endpoints for h and right endpoints
for the linear cost. Above H the additional cost is at most 11,451
per mark. The actual clipped counts are monotone in the available
marks. The checker rounds loss up and accounts for the lower endpoint
L in the table.

Run `python radius_stages.py` with assertions enabled. The last column
includes the repeat debit. If a row fails, its deductions cost at most
11,451 times the budget, leaving at least 280 bits. Some distinct
sample attains this score and Markov's inequality proves the claim.

The conclusion still permits substantial intermediate-frequency mass
and labels with dispersed inside counts. It does not certify 14 draws
unconditionally or change the current proof-size estimate.

# A concentration alternative for large lists

Use the random evaluation model of [RadiusTrim](RadiusTrim.md), including
distinct points on the marked support. For each row, except on an event
of probability at most 2⁻²⁶⁴, **every** marked list of L > 2⁷⁷ distinct
polynomial tuples has a sublist of size 2³⁰ with mark divergence above δ.

| Layer | n | k | m | δ (bits) | η | h | Net bits |
|---|---:|---:|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 78,859 | .055 | .040 | .035 | 21,695,957 |
| L1 | 3,801,088 | 1,556 | 4,622 | .008 | .019 | .011 | 1,175,114 |

Choose a label uniformly in the sublist, then one of its m marks
uniformly. Mark divergence is the relative entropy in bits of that site's
law from uniform on all n sites. There is no pair overlap hypothesis,
including for L1. Individual sites may have zero or high frequency.
The condition concerns sublists, so low divergence on the full list alone
does not suffice. The sublist size is a proof parameter. The claimed
list cap in the low concentration case remains 2⁷⁷.

## Choosing the sampling law

Suppose every such sublist has divergence at most δ. Write X for a
label's zero-one incidence column. Optimize over label laws w with
each weight at most 2⁻³⁰. Set y = E X, p = m/n and

    Φ(w) = sum_j (y_j/m) log₂(y_j/p).

Throughout this polytope Φ ≤ δ by convexity. Its vertices are uniform on
2³⁰ labels, since two fractional coordinates can be perturbed and just
one is impossible by summing weights. Maximize

    Φ(w) − η KL(w || uniform on L).

A maximum exists by continuity. Its value is nonnegative by comparison
with uniform, so KL ≤ δ/η. Let b be the mass on labels at the cap.
Each capped label contributes at least 47 times its mass to KL. By the
log-sum inequality the others contribute at least (1−b) log₂(1−b)
≥ −2b. Hence b ≤ δ/(45η) < h.

On the remaining positive labels R take any perturbation w_i f_i
supported there with E_w f = 0. Both signs are feasible locally, and
sites of zero frequency remain zero. The second derivative test gives

    sum_j (E_w f X_j)²/y_j ≤ η m E_w f².

Drop zero sites here and below. Put Z = X / sqrt(y) coordinatewise,
A = E ZZᵀ and A_R = E 1_R ZZᵀ. Taking f to be the centered projection
of Z onto any vector on R, zero elsewhere, gives by Cauchy–Schwarz

    A_R ≤ η m I + g gᵀ/(1−b),    g = E 1_R Z ≤ sqrt(y).

Indeed the inner product of that vector with E f Z equals E f².
The matrix inequality is in positive semidefinite order and the
inequality for g is coordinatewise. This step controls all projections
at once without assuming that marks within a label are independent.

## Clipping under the new law

Draw labels independently with law w. Use a_i, s, B and T from
RadiusTrim. For i previous draws put u_j = Pr[Bin(i,y_j) ≥ 2],
v_j = u_j(1−u_j), and D₀ = diag(sqrt(y_j v_j)). With site expectation
E_* weighted by y_j/m, the following bound holds.

    E (a_i−k)² ≤ E_* [(m u_j−k)²
                   + m² ((η + y_j/(1−h)) v_j + h/4)].

To prove it, Jensen on the mean conditional on the current label gives
the first term. The covariance argument of RadiusTrim applies to any
law w. With q_jl = E X_j X_l, the conditional variance averaged over the
current label is at most

    sum_jl q_jl² sqrt(v_j v_l/(y_j y_l)) = tr(A D₀ A D₀).

For the capped part of the first A this costs at most b m²/4, since
q_jl / sqrt(y_j y_l) ≤ 1 and every label has m marks. For the other
part use the matrix inequality against the positive semidefinite D₀ A D₀.
The identity term costs η m sum_j y_j v_j as A has diagonal one.
The remaining term costs at most

    sum_jl q_jl sqrt(y_j v_j y_l v_l)/(1−b)
      ≤ m sum_j y_j² v_j/(1−b),

by nonnegativity, arithmetic-geometric mean and sum_l q_jl = m y_j.
This proves the bound.

## Score and directed calculation

Use the RadiusTrim score and its square-root tangents with this new
second moment. For each site frequency y write u_i = Pr[Bin(i,y) ≥ 2]
and f_i for the tangent lower bound on the clipped mark count, using
the integrand above for the squared term. Define

    R(y) = [(F−2A−2β) u_t/y + (F−A−β) sum_{i=1}^{t−1} f_i/m]/t
           + β (1−(1−y)^(t−1)).

Here A is the log price from RadiusTrim. The expected score before
constant charges is at least tm E_* R(y), by counting nonsingleton
hits and subtracting two per multiply hit site. The checker lower-bounds

    R(y) + C log₂(y/p) + D (p/y−1)

over 0 < y ≤ 1. Subtract Cδ from that minimum since E_* p/y ≤ 1.

For y ≤ p/64 the adjustment is minimized at p/64 and the checker
bounds the reward terms on the whole interval down to zero. Elsewhere,
on [l,r] use log₂(y/l) ≥ 1.442 (1−l/y), leaving an affine function
of 1/y for the adjustment. The constants for 1/ln 2 follow by summing
four terms of the atanh series at 1/3 and bounding its tail by
2/(9·3⁹) times 9/8. For the tangent use the upper endpoint for the
variance coefficient. Any excess above one multiplies at most 1/4,
leaving a concave quadratic in u_i, bounded below at the endpoints.

Finally, replace each repeat by an unused distinct label with no marks
in this sample. The fixed-pattern argument permits at most m marks per
label. Deleting a hit decreases s by at most one, and loses at most
one late hit, possibly from the promoted third label. Thus B and T
decrease by at most one each. The score loss per repeated label is at
most 132m, and the expected repeat count is at most choose(t,2)/2³⁰.
After this deduction the mean still exceeds 264 bits in each row.
Some distinct sample therefore gives the required score. The single
prior and Markov bound in RadiusTrim apply regardless of the choice of
w or the received table.

Run `python radius_entropy.py` for the integer checks. The remaining
case is a list with concentrated sublists. This argument alone gives
no unconditional draw reduction or proof-size estimate.

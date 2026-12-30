# A conditional one-draw improvement for L0

Let n = 15,204,352, k = 24,838, m = 78,859 and p = m/n. Sample the
evaluation sites independently from a set of 2⁶⁴ distinct field elements.
Consider a list of more than 2⁷⁷ distinct polynomial tuples of degree
below k, each with a chosen set of m matches to the same received table.
Assume the evaluation points are distinct on the union of the chosen
marks. Both the table and the marks may be chosen after sampling.

With probability at least 1 − 2⁻²⁵⁶ there is no such list satisfying
both of the following conditions.

1. The fraction p_j of labels marking each site j lies in [0.9p,1.1p].
2. Write q_jl for the fraction marking both j and l, and r_jl for the
   Pearson correlation of their two mark indicators on a uniform label.
   Then R = sum_jl q_jl max(0,r_jl) / m² ≤ 0.01. This average includes
   diagonal pairs. Equivalently, choose a uniform label and two independent
   uniform sites in its marks, then average the positive part of the correlation.

This reaches the numerical L0 target for 14 draws under the stated
conditions. The constants are for the marked witness, before allowances
for repeats or other protocol charges. The proof uses the ordered-star
lemma in [RadiusBarrier.md](RadiusBarrier.md). It does not assume
independence between sites of a label.

## Sampling and rank

Sample t = 565 labels independently with replacement. Take a star at
every site of occupancy at least five and use the pair factor elsewhere.
Write i for the number of labels earlier than the current one. Conditional
on its marked set H, a mark at a site of frequency y contributes to the
outgoing count A_i exactly when at least four other labels mark it,
including at least one earlier label. Its probability is

    u_i(y) = Pr[Bin(t−1,y) ≥ 4] − (1−y)^i Pr[Bin(t−1−i,y) ≥ 4].

For two sites j,l the covariance of the two contributions conditional
on H is at most max(0,r_jl)/4. Indeed the remaining label pairs are
independent across labels. For nonnegative r, expand each of the two
Boolean events in products of the centered, variance-one Bernoulli
coordinates of its own site. Distinct subsets have zero cross moment,
and a common nonempty subset of size s has cross moment r^s ≤ r.
Cauchy–Schwarz bounds the covariance by r times the product of the
standard deviations, at most r/4. For negative r, conditioning on the
first site's vector makes the probability of the second event decreasing
in each bit. Its covariance with the first increasing event is nonpositive
by the product-measure correlation inequality (or induction on the bits).

Put U_i = A_i/m, a = k/m, and let E_* denote expectation over sites
with weights p_j/m. Averaging the conditional variance just bounded and
applying Jensen to the conditional mean gives

    E U_i = E_* u_i,
    E (U_i−a)² ≤ R/4 + E_* (u_i−a)².

For any d_i > 0, use |v| ≤ v²/(2d_i) + d_i/2 in the formula for a
minimum. This yields

    E min(k,A_i) ≥ m E_* f_i(u_i),
    f_i(u) = (u+a)/2 − (u−a)²/(4d_i) − d_i/4 − 0.01/(16d_i).

In particular, the expected ordered-star rank lower bound is at least
sum_j p_j sum_i f_i(u_i(p_j)). No concentration assumption on the actual
rank is required.

## Per-site weights and directed numerical proof

Use x = 2⁻⁴⁹, z = 2³² and b_c = 192⁻ᶜ/4 for c ≥ 5, zero otherwise.
The normalizer Z is below 4 by direct rational arithmetic. For C binomial
with parameters t,y, let P_c = Pr[C=c]. A lower bound on the expected
net log reward per site, including rank credit but before subtracting
the global rank charge, is

    G(y) = 32 P₂ + 33.58 P₃ + 34.58 P₄
         − 2 Pr[C≥5] − 7.59 E[C 1_{C≥5}] − 2
         + 49 y sum_i f_i(u_i(y)).

Run `python radius_covariance.py` from this directory. The checker uses
rational constants and integer intervals with denominator 10¹². It
constructs positive tangent parameters using integer square roots and
bounds G on 500 consecutive intervals. The two tails are increasing,
each binomial point mass is unimodal, and u_i is increasing by coupling.
Concavity of f_i makes its minimum on an interval occur at an endpoint.
A linear function of y−p sums to zero over the n sites. Subtracting
one such function before taking the minimum gives

    sum_j G(p_j) − 49(t−1)k ≥ 5,199,337 bits.

The rank lemma requires distinct sampled identities. The numerical score
defined using the outgoing counts still exists for repeats. Its net
value is at most 25tm since the rank credit cannot exceed the global
charge, star log weights are negative, and each positive pair reward
costs two marks and gives at most 50 bits. Repeats occur with probability
at most choose(t,2)/2⁷⁷, so they contribute less than one bit to the
upper bound on the mean. Consequently some distinct sample has score
at least 256. The ordered-star probability bound applies without a
union over lists.

## Remaining cases

If H,H' are independent random labels and B is their mark overlap,
E B² = sum_jl q_jl². Under condition 1 a sufficient test for condition 2
is E B² ≤ 288,631, since

    R ≤ E B² / (m² · 0.9p · (1−1.1p)).

The elementary degree bound gives B ≤ 24,837 for distinct labels.
Together with E B ≤ 1.1pm this only yields an upper bound around
11.2 million on E B² including the negligible diagonal term. Therefore
the conditional theorem leaves a genuine gap in the argument. Neither
flat frequencies nor the correlation test is part of the protocol.

### A flat incidence example that fails the correlation test

This is an example of mark sets only. It makes no claim that the actual
evaluation constraints can be met. It shows why the set sizes, pairwise
overlap and list cardinality alone cannot supply the missing implication.

Use 191¹¹ labels, one for each polynomial over F₁₉₁ of degree at most ten.
Partition the n positions into 77 groups, each containing 191 disjoint
blocks indexed by field elements. Start with 62 groups of block length
1,034 and 15 groups of length 1,033, then add one position to each of
179 blocks. This gives exactly n. In each group select one block by
evaluating the label at a distinct field point. Take 1,025 marks in each
of the first 11 groups and 1,024 elsewhere, totaling 78,859. Within a
selected block omit the surplus (at most 11) in one cyclic run starting
at offset 5s, where s is the integer representative of an evaluation at
a fixed 78th field point.

Distinct labels overlap in at most 10 × 1,025 sites. The two evaluation
values for a group and the rotation are independent uniform field elements.
Any site is omitted by at most three of the 191 offsets, so its frequency
is between 188/191² and 1/191, well within the flatness interval. Any two
sites in a common block have joint frequency at least 185/191², hence
correlation at least 184/191. Since a label marks at least 1,024 sites
in each of its 77 selected blocks,

    R ≥ (184/191) · 77 · 1,024² / 78,859² > 0.0125.

A proof using only the incidence constraints must therefore handle
clusters too. In this example almost all sites in a block share a common
occupancy mask. Charging for repeated masks jointly is a possible way
to exploit the same structure that increases the rank variance.

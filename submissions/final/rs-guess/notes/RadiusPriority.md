# Two kinds of site at the 14-draw threshold

At the [RadiusMiddle](RadiusMiddle.md) layout, L0 needs m = 66,930
marks to pass the individual 14-draw mandatory search screen. Here
is a conditional exclusion at that threshold. It applies to lists
with very different frequencies on two groups of sites. The proof
spends the interpolation budget on the frequent sites first. On
the others it uses any pair of hits, gaining a multiplicity factor
even if a site first becomes popular very late in the sample.

## Statement

Draw n = 12,582,912 independent uniform points from a set of 2⁶⁴
distinct field elements. Consider distinct polynomial tuples of degree
below k = 24,838, each marking m agreements to one table with distinct
evaluation points on the union of marks. Choose any probability law
on the labels with largest atom at most 2⁻⁵³. Let y_j be the probability
of marking j. Choose any set P of sites with y_j ≥ p throughout P.
Write C for the number of marks in P on a random label. The law,
table, labels, marks and P can all follow the draws.

Except with probability at most 2⁻²⁸⁰, every such choice satisfies
the following strict inequality for **every** applicable row.

    E (C−H)₊ + 3.1 E (L−C)₊ + Σ_{j outside P} (y_j−.0019)₊ > budget.

| p | L | H | Budget |
|---:|---:|---:|---:|
| .020 | 22,500 | 44,000 | 416 |
| .025 | 20,000 | 46,000 | 310 |
| .030 | 20,000 | 47,000 | 473 |
| .035 | 20,000 | 45,000 | 2,872 |
| .035 | 20,000 | 47,000 | 1,182 |
| .035 | 20,000 | 48,000 | 330 |
| .035 | 20,000 | 48,200 | 158 |
| .040 | 20,000 | 48,500 | 426 |
| .050 | 20,000 | 49,500 | 289 |
| .070 | 20,000 | 50,500 | 238 |

For example, consider frequencies near .0361 in P and .00169
elsewhere, with 71.6% of marks in P on average. If every label
has between 20,000 and 48,000 marks in P, the sixth row excludes
this profile, even allowing 330 units of total outside excess.
The mean alone does not ensure the per-label condition. There is
no restriction on pair correlations beyond the polynomial degree
bound. Uniform sampling from any 2⁵³ labels qualifies. The protocol
cap remains 2⁷⁷.

## One prior for all rows

Take t = 1,075 ordered labels. At each site independently choose
an empty description with probability .416, an inside mask with
probability .104, or an outside pair with probability .480. For the
mask mark each slot independently with probability 1/50. Discard masks
of size below two. Choose pairs uniformly from the t choose 2 options.
Store the kind with each occupied site. The prior never needs P.

For an actual sample, retain the first two hits at each multiply
hit site in P. In each slot retain any min(k,A) of its A further
hits in P, meaning hits with at least two predecessors there.
Let B be the sum of those retained late counts and T their sum
before clipping. Outside P use any pair at each multiply hit site.
Write s and z for the numbers of inside and outside occupied sites.
The order argument of [RadiusTrim](RadiusTrim.md) gives codimension
at least s+z+B−K with K = (t−1)k. On outside sites the description
has only two hits, so none can use up a late-hit allowance.

Use W = 100,000 and base-two logs. Take F and R rounded down to
units of 2⁻²⁴ from log(2⁶⁴/(k+W)) and log(1/49), and G rounded up
from log(1+k/W). By [RadiusDimension](RadiusDimension.md), summing
the prior times

    2^[F(s+z+B−K) − GK − log(K+1)]

over realized descriptions has expectation at most one if F is
exact. For rounding, round down the coefficient on s+z+B and
round **up** the cost on K, or use the trivial probability bound
when s+z+B−K ≤ 0. The checker uses this latter option implicitly.

Fix a row. Write β for log binom(H,k)/(H−k) rounded down in the
same units. By concavity of log binom(A,k) for A ≥ k, the logarithm
of the number of inside choices is at least

    β [T−B−Σ_slots (C−H)₊].

Indeed truncating A at H loses at most (C−H)₊ in the chord bound.
Outside, an occupancy c ≥ 2 gives binom(c,2) choices. The resulting
colored descriptions are distinct. Define

    b = F + R − β,
    e = F + 2R + log(.104/.416) + t log(49/50) − 2β,
    f = F + log(.480/(.416 binom(t,2))).

Round down the remaining log terms. The log of the realized sum is
at least the following score for any distinct sample, writing c_j
for its raw occupancy.

    b B + β (T+2s) − β Σ_slots (C−H)₊ + e s
      + Σ_{j outside P, c_j≥2} [f + log binom(c_j,2)]
      + n log .416 − (F+G)K − log(K+1).

All rows bound the same random variable. In particular β is used
only in the proof of multiplicity.

## The outside contribution

Draw labels independently with replacement. For Y binomial with
parameters t and y, let g(y) be the expectation of the bracket
above, treated as zero for Y < 2. The checker proves

    g(y) ≥ 10678 min(y,.0019) − d,    d ≤ 2.520918.

It uses the increasing binomial tails for occupancies 2 through
18 with weights f and log((c+1)/(c−1)) for c = 2,…,17. On each
interval of width 10⁻⁶ up to .0019 take the tails at its left end
and the line at its right end. Above .0019 use monotonicity.
The resulting d satisfies −d ≤ e ≤ 0. Hence e s ≥ −d |P|, and
together the sites pay just one debit nd. The outside linear term
is 10678 times m−E C less 10678 times the outside excess.

## The inside contribution

Condition on a current label U. For any h ≤ C of its inside marks,
thin each earlier hit at j independently with probability of retention
p/y_j. This device is used only to lower-bound B. Each chosen site
now has late probability u_i = Pr[Bin(i,p) ≥ 2] after i earlier
slots. For any one thinned earlier draw let q_jl be its joint
inclusion probabilities. For a chosen j,

    Σ_l q_jl ≤ (k−1)p + m · 2⁻⁵³ ≤ kp.

Indeed every other label shares at most k−1 marks with U by polynomial
root counting, and a repeated U has probability at most 2⁻⁵³.
The correlation argument of [RadiusTrim](RadiusTrim.md) bounds the
covariance of two late indicators by q_jl u_i(1−u_i)/p. Thus the
thinned late count has mean h u_i and variance at most kh u_i(1−u_i).
For h ≥ k the expected clipped count is at least

    max(k u_i, (h u_i+k−√((h u_i−k)²+kh u_i(1−u_i)))/2).

The first option is the chord on [0,h]. The second follows by
Cauchy–Schwarz on the absolute deviation from k. For h ≤ k use
h u_i. Sum over i = 1,…,t−1 to get B₀(h). Also T+2s counts inside
hits with a companion, so its expectation is at least t a E C
where a = 1−(1−p)^(t−1).

After including the outside linear term, a lower bound per label,
averaged under the label law, is

    b B₀(h) + β t [a C−(C−H)₊] + 10678(m−C).

For C ≤ k take h = C. Its slope is positive and at most 33,000.
For k ≤ C ≤ H partition into intervals of length at most 50, use
h equal to the left endpoint and evaluate the remaining decreasing
linear term on the right. Above H retain the last h and lose at
most 10,679 bits per excess mark. These bounds use monotonicity of
the actual clipped count under adding marks, without requiring the
formula for B₀ to be monotone.

Run `python radius_priority.py` with assertions enabled. It checks
a mean score of at least 282 bits whenever the stated inequality
fails, since 3.1 · 10679 exceeds 33000. The score on repeated samples
is at most 100tm by B ≤ tm, T+2s ≤ tm, z ≤ tm/2 and the displayed
coefficients. The repeat contribution is below one bit because
100tm binom(t,2) < 2⁵³. Some distinct sample therefore gives at
least 280 bits. Markov's inequality proves the claim.

The remaining problem is to cover distributions that evade every
row, including ones with many sites at intermediate frequencies.
This does not yet justify dropping a draw in the selector.

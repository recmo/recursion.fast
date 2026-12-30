# How often must the matching polynomials have different slopes?

Here is a conditional exclusion at all three balanced targets in
[RadiusBlend](RadiusBlend.md). It uses the binary characteristic to
translate high multiplicity agreement into ordinary agreement at a
lower degree. It concerns the actual polynomials, including at singular
realizations. The list caps stay fixed.

Draw n independent uniform points from a set of size 2⁶⁴ in a field
of characteristic two. As before, require distinct points on the union
of marked sites. Suppose more than the indicated cap of distinct
polynomial tuples of degree below k each have m chosen agreements with
one table. Set p=m/n. Assume every site frequency lies in [0.99p,1.01p]
and the average positive correlation R of [RadiusCovariance](RadiusCovariance.md)
is at most the number shown. Both refer to the original marks.

At each site, partition the matching labels among the marked labels by
their residue modulo (Z−x)^h, using all tuple lanes, where x is the site
location. Keep a largest class and count every other mark as a deletion.
Let Δ_h be the deleted fraction of all marks. For h=2 this is disagreement
with the most frequent formal derivative among the marked labels.
For larger h this uses Hasse derivatives of orders below h.

Except with probability below 2⁻²⁶⁷ across the nine tests together,
every such list satisfies the following strict lower bounds.

| Layer | n | k | m | Cap | Max R | Δ₂ | Δ₄ | Δ₈ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| L0 | 14,155,776 | 21,734 | 48,902 | 2⁷⁷ | .001 | 10% | 19% | 23.5% |
| L1 | 4,980,736 | 1,362 | 3,065 | 2⁷⁷ | .001 | 7.4% | 16.3% | 21.3% |
| L2 | 2,490,368 | 101 | 228 | 2⁷⁶ | .006 | 3.9% | 13% | 18% |

## Passing to ordinary marks

Over the algebraic closure, write each lane uniquely as

    f(Z) = sum_{a=0}^{h−1} Z^a g_a(Z)^h.

Group coefficients by degree modulo h and take their unique h-th roots.
Here h is a power of two, so each g_a has degree below d=ceil(k/h).
Modulo (Z−x)^h the powers g_a(Z)^h reduce to g_a(x)^h.
The first h powers of Z are a basis of the quotient. Consequently the
retained marks give ordinary matches to a single table for the expanded
tuples of g_a, which remain distinct. The expanded table and the choices
of classes cost no description bits since only incidences are tested.

## Charging deletions

Sample t labels with replacement. Let s count sites hit at least twice,
a_i count marks of label i with two earlier hits, and B=sum_i min(d,a_i).
Initially compute these on the original marks. Add primes for the same
counts after deletion. Use [RadiusTrim](RadiusTrim.md) with dimension d,
W=2d, J=1/p and no multiplicity bonus. Take F rounded down to hundredths
from 64−log₂(3d) and A rounded up from log₂(1/p). Put K=(t−1)d.
For a distinct sample the following score on the retained marks suffices
to exclude a list if it reaches 271 bits, with failure at most 2⁻²⁷¹.

    (F−2A)s' + (F−A)B' − (F+.59)K − 1.45tm − 40.

Indeed trimming after the first two hits gives weight 2s'+B' and
codimension at least s'+B'−K. Use prior mass p per hit before
normalizing by (1+p)^(nt). We used log₂(3/2)<.59, log₂ e<1.45 and
K+1 ≤ 2⁴⁰. The pattern bound allows different retained counts per label.

Deleting a single hit at occupancy two decreases s by one and leaves
B alone. At occupancy above two it removes exactly one late contribution,
either the deleted hit itself or the former third hit. Thus B drops
by at most one and s stays fixed. Singletons are free. The expected
loss from the unprimed score is at most

    (F−A)tm Δ_h [1−(1−1.01p)^(t−1)].

Indeed each deleted mark of a sampled label can cost only if at least
one other sampled label originally marked that site. This estimate
allows completely correlated deletion decisions.

## Checking the unprimed score

Write u_i = Pr[Bin(i,.99p) ≥ 2]. Then E s ≥ n u_t. Given the current
label and i predecessors, its late count has conditional mean μ ≥ m u_i.
By the covariance bound of RadiusCovariance, the average conditional
variance is at most m²R/4. The late event is increasing in the i
independent labels at each site, as required there. With conditional
variance V the expected clipped count is at least

    (μ+d−sqrt((μ−d)²+V))/2.

Use the absolute value formula for the minimum and Cauchy–Schwarz.
This lower bound is increasing in μ. Replace μ by m u_i and average
using concavity of the square root, substituting m²R/4 for V.
Sum from i=0 through t−1 for E B.

Run `python radius_jets.py`. The sample sizes for h=2,4,8 are
609/420/317, 3555/2440/1827 and 25530/17811/13573. The program rounds
the binomial tails and square roots outwards. If Δ_h is at most the
tabulated value, the smallest expected score lower bound is 201,190
bits. Repeated samples contribute at most 64tm choose(t,2)/2⁷⁶ < 1 bit
to the upper bound on the expectation since 2s'+B' ≤ tm. Thus a
distinct sample attains 271 bits. Union over nine tests.

## Remaining gap

Different slopes supply nonzero columns in the location derivative
matrix of [RadiusJacobian](RadiusJacobian.md) when both classes are
sampled. This does not imply independence modulo the polynomial
coefficient columns. A list with dispersed slopes can satisfy all
nine inequalities. The proof also leaves frequency and correlation
outliers untreated and gives no unconditional change to the draw counts.

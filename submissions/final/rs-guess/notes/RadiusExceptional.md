# A fixed-packing 13/10/8 target and a restriction outside popular sites

The 14/16/16 packing admits a conditional selector model below 32 KiB
without increasing the commitment permutation count. The required
ordinary list bounds are open. This note proves them inside all
low-dimensional affine subspaces and gives a separate restriction
on larger lists. It permits a set of exceptional sites to account
for a large part of the mean overlap.

## Target

Use the random evaluation model of [RadiusFlats](RadiusFlats.md).
On each layer take n independent uniform draws from a set of 2⁶⁴
distinct elements in characteristic two. Labels are distinct tuples
of polynomials of degree below k marking m matches to one common
table. Locations on the union of marks must be distinct. The list,
marks, table and exceptional sets can follow the draws.

| Layer | n | k | Target m | List cap | Draws | Marked radius |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 13,369,344 | 24,838 | 45,000 | 2⁷⁷ | 13 | 99.66341% |
| L1 | 5,242,880 | 1,556 | 3,180 | 2⁷⁷ | 10 | 99.93935% |
| L2 | 2,621,440 | 101 | 230 | 2⁷⁶ | 8 | 99.99123% |

### Work and size if the full list bounds hold

The complete committed rows use 224/256/256 bytes, including the
column recovered on the last layer. Counting a 32-byte key, five-byte
header and 136-byte rate gives 2/3/3 leaf permutations. Each tree also
uses n−1 internal permutations. This totals **71,565,309**, below the
71,827,453 in [RadiusAdaptive](RadiusAdaptive.md). The different
16/16/14 balanced example in [RadiusBlend](RadiusBlend.md) would cost
4 · 14,155,776 + 4 · 4,980,736 + 3 · 2,490,368 − 3 = 84,017,149
by the same calculation. The distribution of work across layers
also matters for timing.

The 20-position allowances and 1600/295 split yield tickets
7,005,970,189,717 / 6,991,049,311,990 / 7,330,842,274,891.
Minimum grades are 230/230/234 bits. Keep the 8,232 fixed bytes
outside the opened rows, adding 13 · 224 + 10 · 256 + 8 · 240.
With 14 optional windows the mandatory nonce exhaustion bound is
below 1.47 · 10⁻³⁵. In the independent geometric model the mean
mandatory work is 8.2722 million trials and the probability that
mandatory work exceeds 28.3 million trials is below .001545.

Run `python radius_budget.py` for the selector experiment. Train
once on 100,000 samples with seed 401, price 5, target 32,768 and
bonus 2,000. The target bonus acts on the rounded training state.
Each holdout uses 200,000 samples and actual modeled byte counts.

| Seed | Mean bytes | p99 bytes | Below 32 KiB | Mean trials | p99 trials rounded up | Over 28.3 M |
|---:|---:|---:|---:|---:|---:|---:|
| 571019 | 32,556.68 | 33,030 | 84.1655% | 15,753,060 | 27,475,776 | .7640% |
| 820173 | 32,556.22 | 33,031 | 84.1610% | 15,739,820 | 27,460,661 | .7595% |

This measures neither verifier nor secure replay time. It assumes
the same packing, fixed-cost savings and selector implementation
model as RadiusAdaptive. The size target is missed on part of the
distribution even under the proposed bounds.

## What can be proved at these parameters

Except with probability at most 291 · 2⁻²⁸⁰ over the evaluation
domains, both conclusions below hold simultaneously.

First, the number of labels in **any** coefficient affine subspace
of dimension at most R is bounded as follows. No overlap restriction
is required here. Apply the RadiusFlats induction with
[radius_budget.json](../radius_budget.json), using respectively 45,
80 and 70 trials.

| Layer | R | Maximum inside the subspace |
|---|---:|---:|
| L0 | 22 | 27,356,901,581,565,242,363,548 |
| L1 | 22 | 147,960,175,288,769,999,463,490 |
| L2 | 11 | 26,600,675,729,295,742,483,859 |

Second, take a finite list above the layer cap. Choose any set E
of up to H sites. Let C count a uniform label's marks in E and
assume E[C] ≤ k. Write σ = E[(C−k)₊]. Define y_j as the fraction
marking site j outside E, setting y_j=0 on E. Require only

    Σ_j y_j² ≤ 1.02 (m−E[C])²/n.                              (1)

This tests the remaining overlap after removing E. For H=k the
mean condition is automatic and σ=0. For the larger H a sufficient
condition for zero σ is that every label marks at most k sites in E.

| Layer | Sample size t | B at H=k | Larger H | B at larger H |
|---|---:|---:|---:|---:|
| L0 | 1,282 | 418,990 | 49,676 | 402,913 |
| L1 | 6,001 | 173,374 | 6,224 | 89,712 |
| L2 | 36,358 | 50,562 | 707 | 24,890 |

There must be an ordered sample of t distinct labels with a space of
polynomial stress images **outside E** of dimension at least B−tσ,
in the sense made precise below. In particular these conditions
cannot be explained by dependencies entirely on the popular sites.
The claim is vacuous if the adjusted bound is nonpositive.

## Conditional geometry and erasing the exceptional sites

Fix E and condition on its locations. Keep every incidence there.
Outside E discard singletons and retain only the first ten hits at
each other site. Use a scalar projection separating the full list,
anchor the first sample label at zero and work at the generic point
of a component through the realization. Let K=(t−1)k and d be the
transcendence degree of the anchored coefficients. Since the retained
outside locations are roots of nonzero differences, d is at least
the projection dimension onto these locations.

Outside E use the planes and local test rows of
[RadiusMultidegree](RadiusMultidegree.md). On E the locations are
fixed, so variations have equal values there. Use any basis of the
annihilator of the constant vector on each nonempty inside mask.
Thus an occupancy c contributes (c−1)₊ rows inside and
(min(c,10)−2)₊ outside. Write T for the sum. For any min(T,K) of
the test rows there are at least d−(K−T)₊ independent dependencies,
because the full matrix kills the d coefficient variations.

The residues λ_ij of a dependency sum to zero at each site and obey
the k moment equations at each label, as in [RadiusStress](RadiusStress.md).
Output only the array of polynomials

    P_j(U) = Σ_i λ_ij f_i(U),   j outside E.

At each outside site with affinely independent retained labels this
recovers all its residues. Independence at the observed point persists
generically. For J dependent outside groups the loss in dimension
from their local kernels is at most 8J. Once outside residues are zero,
each label i has at most (C_i−k)₊ free inside residues by Vandermonde
interpolation at its C_i distinct inside points. The local bases
ensure that residues determine the dependency. Consequently the image
dimension for every such row choice is at least

    d − (K−T)₊ − 8J − Σ_i (C_i−k)₊.                           (2)

The final term has iid mean tσ. This argument allows the exceptional
masks to have arbitrary occupancies, even all t slots at one site.

## Counting components while crediting identified labels

Use base-two logs. For a fixed layer and H, partition E[C]/k into
16 intervals with endpoints i/16 and (i+1)/16. For interval i set
q=(2i+1)k/(32H). Choose E uniformly among all sets of size at most
H, costing at most H log(3n/H) bits by bounding the partial binomial
sum at H/n. Independently include each slot in each inside mask with
probability q. Outside use the product prior of RadiusMultidegree
at p=m/n including the capped bucket. Use W=2^w with w=12,7,1,
respectively, and F=64−w.

For a fixed pattern let s denote the number of retained outside sites.
By the multidegree bound, the probability of a component through a
realization with outside projection dimension ≤ D is at most

    2^(FD) ∏_{j occupied outside} [(W+(k−1)(c_j−1))/2⁶⁴],

where c_j is the retained count. Inside equations are linear in the
coefficients. In the degree bookkeeping they cost a factor H₀,
evaluated at one, and do not increase the bound. The conditional
estimate is uniform in the locations of E.

Let S be the sum of the outside g scores of RadiusMultidegree plus
the log prior for E and the inside masks divided by F. For each
pattern and each D from 0 to s, sum the realized indicator above
times prior divided by its probability bound and by n+1. The total
has expectation at most one, so exceeds 2²⁸⁰ with probability at
most 2⁻²⁸⁰. On the good event, for each distinct sample pick a
component through its realization and use its actual projection
dimension as D. The log weight is at least F(S−d)−24.

If L slots are identified by having at least k retained marks, the
pattern specifies at most N^(t−L) ordered samples for a list of size
N. This also bounds the multiplicity of a pattern and D together.
Writing b for the log cap, we therefore credit bL bits as in
[RadiusIdentity](RadiusIdentity.md). For total retained marks A,

    L ≥ (A−t(k−1))/(m−k+1).

Apply Jensen to the log of the sum over distinct samples, including
the falling factorial factor (N)_t/N^t. Repeated slots in iid
sampling have probability at most binom(t,2)/N. The score before
the reserve and after subtracting the nonnegative desired image
bound is at most 64n+bt bits. The checked inequality
(64n+bt+4) binom(t,2) < 2ᵇ pays for repeats and the log falling
factorial in one bit. Thus a sufficient inequality, by (2), is

    E[S + b(A−t(k−1))/(F(m−k+1)) − (K−T)₊ − 8J] − 305/F > B.  (3)

Indeed if every sample failed, its d would be less than the desired
bound plus the losses in (2). The iid expectation of the final loss
in (2) cancels tσ. The remaining reserve covers 280 bits, 24 bits
for dimension and one bit for repeats. This argument charges one
event per interval, independently of the size of the original list.

## Directed check of (3)

Run `python radius_exceptional.py` with assertions enabled.
The checker includes all affine trials and the 3 · 2 · 16 pattern
trials. It uses the debit for 8 E[J] from RadiusMultidegree. For
T, adding one slot to the others increases the count by between
zero and m, including the uncapped inside part. Thus the same
covariance bound applies at λ=Pr[T<K], subtracting
m sqrt(t λ(1−λ))/2 from the expected score with λ(T−K) added.

Write a=E[C]/m. For inside hits X=tma in expectation, charge

    [X log q + (tH−X) log(1−q) − H log(3n/H)] / F

and add λ(X−H) plus bX/(F(m−k+1)). These are lower bounds even
when |E|<H. Outside add the same identity credit per retained mark.
Use the four quadratic minorants in RadiusMultidegree for the joint
score with λ times outside rows. Extend the sum to all n sites by
charging an extra nonpositive empty score at sites in E. Under (1)
the mean of r=y_j/p is 1−a and the mean of (r−1)² is at most

    a² + .02 (1−a)².

Consequently a minorant base + slope (r−1) − loss (r−1)² gives the
lower mean base − slope a − loss [a²+.02(1−a)²]. This is concave
in a. Checking both endpoints of the interval suffices, including
after linear interpolation in λ and taking the minimum over λ.
The same thousandth grid and outward square root rounding apply.
All numerical bounds concern the stated necessary conditions. A
full decoding proof must still exclude these high-rank families and
cover lists without a suitable exceptional set.

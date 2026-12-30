# A concentration requirement at the 14-draw threshold

Keep the L0 domain of [RadiusSpectral](RadiusSpectral.md). Take
n = 12,582,912 independent uniform draws from a set of 2⁶⁴ distinct
field elements and k = 24,838. Each label is a distinct polynomial
tuple of degree below k marking m = 66,771 agreements with one
common table. Assume distinct evaluation points on the marked support.
All the other choices can follow the draws.

For a nonempty finite set A of labels, choose a uniform label and a
uniform mark of that label. Write D(A) for the divergence in bits of
this site's law from uniform on all n sites. More generally let D(w)
refer to any law w on labels. With X the mark indicator vector, y = E X,
p = m/n and site law * giving mass y_j/m, this means

    D(w) = E_* log₂(y/p).

Except on one event of probability at most 108 · 2⁻²⁸⁰ the following
holds simultaneously. For every set A of M labels and every integer
s ≥ 256 with 2¹⁵ s < M, there is a subset B of exactly s labels with

    D(B) ≥ min(.38, D(A) + .016 log₂(M/(2¹⁵ s))).                 (1)

In particular M > 2⁷⁷ forces a subset of size 2³⁸ with divergence
at least .38 bits. The mean intersection of two independent uniform
labels there, including repeats, satisfies

    Σ y_j² = m E_* y ≥ (m²/n) 2^.38 > 461.

The flat reference value is about 354.32. Thus a bound of 461 on
the mean overlap in **every** subset of that size suffices for the
14-draw marked threshold. A bound on the full-list average alone
does not suffice for this argument. The new marked radius would be
99.46935%, compared with 99.31653% unconditionally. As before the
draw calculation separately reserves 20 positions for repeated
points. No change to the list cap is used.

## Allowing some active caps

Set N = 2¹⁵ s and η = .016. Maximize D(w) + η H(w) over probability
vectors with atoms at most 1/N, with entropy H in bits. A maximum
exists by compactness. By convexity, any distribution with atoms
at most 1/s has divergence at most the maximum divergence of a
uniform s-subset. Indeed each vertex of this polytope must be
uniform on s labels, as two fractional coordinates can be perturbed
in both directions and a single fractional coordinate cannot give
the required sum. Thus D(w) ≥ .38 immediately gives (1).

Suppose at least s labels are capped. For any positive label U write

    g_U = E_U log₂(y/p) − η log₂ w_U,

where E_U averages over its m marks. Up to an additive constant these
are the gradient entries on the positive support. Every capped entry
is at least every positive uncapped one by one-sided transfers.
Consequently the uniform average over the s largest capped entries
is at least the w-average, even if all positive labels are capped.
By comparison with the uniform distribution on A this is at least
D(A) + η log₂ M. Let B consist of those s labels. Then

    D(B) ≥ E_{U uniform on B} E_U log₂(y/p)
         ≥ D(A) + η log₂(M/N).

The first inequality is nonnegativity of the relative entropy of the
site law of B against the site law of w. This proves (1) in this case.

It remains to exclude D(w) < .38 with total capped mass b < 2⁻¹⁵.
Every label has E_U y ≤ (k−1)/m + 1/N < a = k/m by the root count,
as in RadiusSpectral.

## The variance penalty for the exceptional labels

Write R for the positive uncapped labels and z = E[X | R].
For any vector v, taking perturbations supported on R in the
second derivative test from RadiusSpectral gives

    (1−b) Var(Σ X_j v_j / m | R) ≤ η Var_* v.

In detail, for centered f vanishing off R the second derivative gives
Σ (E f X_j)²/y_j ≤ η m E f². Take f equal on R to the sum of v on
a label minus its conditional mean there. Subtract E_* v from all
entries of v and apply Cauchy–Schwarz. This proves the inequality.
In particular, writing ≼ for positive semidefinite order,

    Cov X ≼ η m diag(y) + Σ_{U capped} w_U (X_U−z)(X_U−z)ᵀ.       (2)

Indeed centering all labels at z can only increase the second moment
matrix relative to centering at y.

After i independent earlier draws, let D_j indicate at least two
hits at site j, u = Pr[Bin(i,y) ≥ 2], μ = E_* u and S = E_* D.
Write L = Σ X_j D_j for the number of late hits of a fresh label.
Conditionally on the earlier draws the variance of L/m is at most
η S(1−S) + b by centering at the conditional mean on R. The squared
error of each capped label relative to this center is at most one.
Hence

    E (L/m−a)² ≤ (μ−a)² + η μ(1−μ) + (1−η) Var S + b.

For the other use of (2) we claim

    Var S ≤ η E_* [u(1−u)y/(1−y)] + 2b.                        (3)

Omit deterministic coordinates. Use the orthonormal expansion of
D_j−u from RadiusSpectral, with coefficients c_{j,H} for nonempty
subsets H of earlier draws. Let v_j be unit Gram vectors for the
single-label correlation matrix. For a subset H of size h the
correlation matrix raised entrywise to power h is obtained by
normalizing (2) by the coordinate standard deviations and taking
entrywise products with the Gram matrix of v_j tensor-powered h−1
times. For h=1 use the all-ones matrix. This preserves the order.
The diagonal term gives exactly the first term in (3) after summing
over H. For each capped U, its extra term before multiplying by w_U is

    Σ_H ‖Σ_j (y_j/m) c_{j,H} (X_U(j)−z_j)
                   v_j^{⊗(h−1)} / √(y_j(1−y_j))‖²
    ≤ Σ_j (X_U(j)−z_j)² u_j(1−u_j)/(m(1−y_j)) ≤ 2.

Use Jensen with omitted mass placed at zero, then Parseval. The
important cancellation is the factor y_j. For i ≥ 3 and y ≤ 3/4,
u(1−u)/(1−y) ≤ 1 by the variance bound 1/4. For y > 3/4 use
1−u ≤ (1−y)²(1+2y) by looking only at the first three draws.
Thus u(1−u)/(1−y) ≤ 1 here too. Sum the squared differences using
Σ_j (X_U(j)−z_j)² ≤ Σ_j (X_U(j)+z_j) = 2m. When i = 2 use
u = y², so u(1−u)/(y(1−y)) = y(1+y) ≤ 2. Bound the squared
difference by one and sum y_j/m instead. When i ≤ 1, u = 0.
This proves (3) without assuming independence between sites.

## Numerical certificate

Run `python radius_spectral.py --concentration` with assertions enabled.
The checker reads `radius_concentration.json.gz`. Use the same
trimmed pattern priors, regression bounds and interval arithmetic as
RadiusSpectral with the following changes.

* Replace the two divergence-band constraints with h−7 and
  log₂(a/p)−h−.38−10⁻⁶, where h = log₂(a/max(y,10⁻¹⁰)).
  Their expectations are nonpositive since log₂(a/p) < 7,
  D(w) < .38 and clamping costs at most 2n/(m · 10¹⁰).
* Use η = .016 and add 3 · 2⁻¹⁵ to the second moment bound
  before the square-root tangent. This covers b + (1−η)2b
  for every trial. The collision allowance uses 1/N ≤ 2⁻²³.

The 31 leaves contain 108 fixed trials. Each costs at most 2⁻²⁸⁰
by the same trimmed pattern count. The priors depend on neither M
nor s. No additional union over these choices is needed. The
calculation excludes the remaining low-divergence, low-capped-mass
case. It leaves open how to exclude the concentrated subsets in (1).

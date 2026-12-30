# Isolation at the sampled points

The [grid lemma](RadiusPivot.md) counts masks with too few independent
linear motions. The same count applies when higher degree terms obstruct
those motions. This strengthens the necessary condition on a large list.
The numerical agreement thresholds stay unchanged.

## The test

Use the anchored comparison matrix H of the grid lemma. Fix a realization
f at x, so H(x)f = 0. Work over an infinite extension E of the coefficient
field. Write p = rank H(x). Choose p coefficient directions V such that
H(x)V has independent columns. This removes the kernel at fixed locations.

Freeze a set I of sites. On its complement J allow shifts z and extend
them by zero on I. With b = p + |J| variables Z = (u,z), set

    X = x+z,     F = f+Vu,     g(Z) = H(X)F.

Call the origin isolated if, for some N ≥ 1, every monomial of degree N
is a polynomial combination of the entries of g modulo terms of degree
above N. This is a finite linear test for each N. Define ρ as the minimum
|I| giving isolation for some V. Freezing all sites always works.

Equivalently, in the ring of polynomials in Z with denominators nonzero
at zero, each variable has a power in the ideal (g). Indeed, write the
column m of degree N monomials as m = Ag + Bm with B(0) = 0 by factoring
each higher term. The determinant of Id−B is a unit. Conversely, if all
b powers of exponent a belong to (g), every monomial of degree
b(a−1)+1 belongs to it. Expand denominators by a finite geometric sum
through that degree.

We have **ρ ≤ dim W**. Take J indexing independent columns of Bₓ(x)
modulo the image of H(x), maximal with this property. By the quotient
identity in the grid lemma,

    g = H(X)V u + Σ_{j in J} Bₓ(X)[:,j] zⱼ^eⱼ.

The combined matrix has a square minor nonzero at zero. Its inverse
on those rows puts all u coordinates and all indicated powers in (g).
This also handles multiple roots.

## Grid bound

For a fixed mask the number of grid points admitting any realization
with ρ < D is at most Qᴰ ∏ⱼ(1+hⱼ), with hⱼ = L(k−1)(cⱼ−1).
We prove two elementary facts to construct the separating polynomial.

**Reduce to b equations.** If the entries of g isolate zero, so do
b constant linear combinations Rg. Pad with zeros if needed. If there
are more than b entries, they satisfy a nonzero polynomial relation P.
Indeed, for large q the number of monomials of degree at most q in the
entries exceeds the dimension of polynomials of degree at most
q maxᵢ deg gᵢ in b variables. Choose a vector v with P(v) nonzero and
change coordinates in the space of equations so the last axis maps to v.
Modulo the other equations, the last entry w satisfies P(wv) = 0.
Since P(0) = 0, this kills a positive power of w times a unit. Thus
each variable power formerly in the ideal becomes zero after raising
it to a further power modulo the other equations. Drop w and repeat.

**Determinant fact.** Suppose Rg = D(Z)Z for a square matrix D over this ring.
Then det D is nonzero modulo (Rg). Choose a common exponent a and
a matrix A over the ring above such that ADZ = (Zᵢᵃ)ᵢ. We claim

    det(AD) ≡ ∏ᵢ Zᵢ^(a−1)   mod (Zᵢᵃ : all i).

Replace the rows of AD one by one by those of the diagonal matrix
with entries Zᵢ^(a−1). The difference of consecutive determinants
is the determinant of a matrix whose row i annihilates Z and whose
other rows give Zⱼᵃ. Multiplying by the adjugate puts Zᵢ times this
difference in (Zⱼᵃ : j ≠ i). Cancel Zᵢ by checking monomials after
clearing denominators. This proves the claim. The product survives
modulo the pure powers, since multiplication by any allowed denominator
preserves its nonzero coefficient. If det D belonged to (Rg), then
det A det D would belong to the pure power ideal by the adjugate
identity for A. This is impossible. The empty determinant is 1.

**Separate x.** Work in the quotient by (Rg), a finite dimensional
E-algebra since all variables are nilpotent. For each row at site j
put the following polynomial in column j of C(Y), with other entries
of that row zero,

    ((H(Y)−H(X))F)ᵣ / (Yⱼ−Xⱼ).

Perform polynomial division before evaluation. Set

    Pₓ(Y) = det( R [ H(Y)V | C(Y) restricted to columns J ] ).

At Y = x the matrix before passing to the quotient sends Z to Rg,
since H(x)f = 0. The determinant fact gives Pₓ(x) ≠ 0 in the quotient.

Take another grid point y agreeing on I with rank H(y) ≤ p. If H(y)V
has dependent columns, Pₓ(y) = 0. Otherwise those columns span the
image of H(y) over E. In the quotient,

    R C(y) (y−X) = R H(y) F,

so the left side belongs to the span of R H(y)V. Only columns in J
contribute and some yⱼ−Xⱼ is a unit because y ≠ x. Solving for that
column proves Pₓ(y) = 0.

Apply an E-linear functional nonzero on Pₓ(x). For each j in J the
degree in Yⱼ is below hⱼ. Indeed, expand the determinant of the product
by minors. Each minor uses at most L(cⱼ−1) distinct rows at site j,
and its divided difference column saves one degree. Now multiply by
grid indicators on I, reduce those variables to degrees below Q and
order points by rank exactly as in the grid lemma. The same triangular
evaluation and monomial count finish the proof. There is no charge for
the exponent, the realization, V or R.

## What this forces

In §§2–4 of [the rank test](RadiusPivot.md), count a retained mask as
bad whenever some realization has ρ < D. The bound just proved gives
the same estimate (2). In §3 any bad retention supplies the estimate
on s, and in §4 choose one bad retention per failing prefix. Thus the
sample can require ρ ≥ D for **every** retention keeping at least two
hits at each of the s sites and exactly K extra hits in total. Recompute
p for each retention. The original trimming argument still gives (1)
on the full mask. It only preserves the linear test.
For scalar samples the separate [fiber argument](RadiusFiber.md)
also bounds ρ on the full mask.

In §5 there is no trimming. Replace dim W₃ by ρ for the entire mask
of sites hit at least three times, including in the bound Gₜ. Under
the stated L0 frequency hypothesis, freezing fewer than 4,000 such
sites leaves a surviving monomial at every degree for every V and
realization. The threshold rises to 19,000 under the additional
overlap hypothesis. This makes no assertion about lifting to a curve.

## A quadratic test and a strict example

Let A be the linear part of g and U = ker A. For each left null vector
λ of A take the quadratic part of λg restricted to U. If, for some
r ≥ 2, the products of these quadratics by degree r−2 monomials span
all degree r forms on U, the origin is isolated. Indeed, lift the
products to the ambient variables and subtract them from a degree r
monomial. The remainder vanishes on U as a polynomial, hence is a sum
of linear rows of A times degree r−1 forms by a change of basis.
Replacing those rows by the corresponding equations changes only
higher degrees. This proves the finite test at N = r.

In particular, when U is a line, one nonzero quadratic suffices.
[The exact example](radius_local.py) uses the twelve affine polynomials
and twelve sites from [the GF(64) construction](radius_quadratic.py).
The anchored matrix has rank 21 on 22 coefficients. Adding the twelve
site columns gives rank 27, so dim W = 6. Keep the first 21 coefficient
columns and freeze the last five sites. The resulting 28 by 28 linear
matrix has rank 27. On its kernel generator the unique stress up to
scale gives quadratic coefficient 38 in the checker's field encoding.
Thus ρ ≤ 5. Run `python radius_local.py` to verify these fixed ranks
and the contraction. No parameter search is involved.

For formalization, keep the linear grid proof independent. The reusable
new lemmas are the finite monomial criterion, reduction of generators
and determinant fact. Each ring identity can be cleared of denominators
with nonzero constant term. Only the separation step needs the specific
evaluation matrix. The example establishes strictness, leaving open how
to force isolation uniformly for the proposed list sizes.

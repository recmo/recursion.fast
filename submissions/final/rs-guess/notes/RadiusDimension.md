# A characteristic-independent incidence obstruction

This strengthens the [Jacobian test](RadiusJacobian.md) by counting the
dimensions of entire solution families. It allows singular points and
purely inseparable equations. In particular it applies over the binary
extension field used in this submission. No singleton lower bound is
needed for L2.

## The statement

Use n independent uniform draws from a set of q = 2⁶⁴ distinct elements
of the scalar field. A pattern consists of t labels with at most m
marked sites each. At each site, all marked polynomials of degree below
k have to agree. Require distinct polynomials and distinct evaluation
points on the marked support. Over the algebraic closure, let Y be the
Zariski closure of the set of evaluation vectors admitting this pattern.
One may impose the support distinctness condition before taking closure.
For tuples of polynomials, a generic scalar linear combination preserves
the marked equalities and separates all distinct tuples. There are only
finitely many pairs to separate.

With failure probability at most 2⁻²⁶⁴ per row, **simultaneously for all
patterns** every realized evaluation vector lies on a component of Y of
dimension at least the last column.

| Layer | n | k | m | t | Codimension cutoff c | Minimum dimension n−c+1 |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 52,605 | 1,003 | 10,947,134 | 4,257,219 |
| L1 | 3,801,088 | 1,556 | 4,622 | 1,998 | 2,052,588 | 1,748,501 |
| L2 | 2,752,512 | 101 | 256 | 30,536 | 2,119,435 | 633,078 |

Equivalently, if one can extract a t-label pattern with dim Y ≤ n−c,
the list containing it is excluded except on the indicated event.
The dimension statement alone does not establish that extraction.
It applies to the 13/11/8 agreement targets. The middle layer would
need a further improvement for 10 draws.

## Two degree bounds

Write degree over the algebraic closure. Use the affine hypersurface
form of Bézout's theorem, for example [Dvir, Theorem 2.2](https://www.ias.edu/sites/default/files/math/csdm/08-09/zdvir_extractors_for_varieties.pdf#page=7).
A degree-e hypersurface not containing an irreducible variety cuts its
dimension by one when the intersection is nonempty, and the sum of
the component degrees is at most e times the original degree.

1. For a variety defined by equations of degrees at most D in affine
   space, its irreducible components C satisfy
   sum_C deg(C) D^(-codim C) ≤ 1.
   Start with the ambient space and impose the equations one at a time.
   Keep components on which the next equation vanishes identically.
   Split all others by the hypersurface bound. Discarding duplicates
   and components contained in others only lowers this sum.
2. On an irreducible C of dimension l, take any finite set of points
   with the first n coordinates in a q-element grid and each isolated
   in its fiber over those coordinates. There are at most deg(C) q^l
   such points. For positive dimension, some grid coordinate must be
   nonconstant on C or the set is empty. Slice at all q values of this
   coordinate and induct on the components. Fiber isolation persists
   on each component through a counted point. In dimension zero the
   assertion is immediate. The remaining coordinates need not be grid
   values.

## Weighted slicing without derivatives

For a fixed pattern subtract the last polynomial. Write A(x)f = 0 for
the resulting homogeneous equations with K = (t−1)k coefficients as
in the Jacobian note. Consider grid realizations at which all components
of Y through x have dimension ≤ n−c. Group them by rank r of A.

Choose a common generic slice f = b + L u with r auxiliary coordinates.
At each of the finitely many selected x, A(x)L has full column rank,
so the slice meets the kernel in exactly one point. Generically that
point separates the polynomials. Indeed transversality and separation
are open conditions, and for each x one can take b to be a separating
solution and L transverse. Thus the finite intersection of these
nonempty open conditions is nonempty.

For W ≥ 2 substitute u_i = v_i^W + v_i + a_i. The derivative of the
univariate map is not identically zero, even in characteristic two.
Avoiding finitely many critical values gives W^r distinct lifts per
selected grid point. This auxiliary change of variables does not
require any nonsingularity of the incidence pattern.

In affine space of dimension n+r the new equations have degree at most
D = W+k. Every irreducible component C through a counted lift has
dimension at most n−c. On a nonempty open subset of C the chosen
minor of A L is invertible, the polynomials separate, and the marked
support is distinct. Its projection belongs to Y and the closure of
that projection contains the selected x. The projected closure is
irreducible, hence lies in one component of Y through x. The coordinates
u are rational functions of x by the invertible minor, and each v_i is
algebraic over those functions. This proves the dimension assertion
by transcendence degree. Each lift also has a finite fiber for fixed x.

If C has codimension l then l ≥ r+c. The two degree bounds give, for
the number of selected grid points at this rank,

    W^r · count ≤ sum_{l ≥ r+c} sum_{codim C=l} deg(C) q^(n+r−l)
                ≤ D^(r+c) q^(n−c),

since D ≤ q. Dividing by W^r and then by q^n gives an upper bound
D^c (D/W)^K q^(-c). There is no choice of pivot coordinates to charge.
The same reasoning applies to grid points where the sliced system has
local dimension at most n−c on the separating open set even if Y has
larger components arising from other ranks.

Finally there are at most K+1 ranks and at most (2.72 n/m)^(tm)
patterns, by the binomial sum bound for at most m marked sites per
label. The ordering uses abstract labels, so there is no further factor
for the size of the original list. The checker
`python radius_dimension.py` takes W = 56,468, 2,356 and 147. After
all charges it gives respective lower bounds on the negative binary
logarithm of failure of 1,419,125, 1,829,261 and 479,734.

## A combinatorial sufficient condition and its limitation

Order the labels arbitrarily. Let a_i count sites marked by label i
and at least two earlier labels. Let s count sites marked at least
twice. Then

    dim Y ≤ n − s + sum_{i=2}^t max(0,k−a_i).

To see this take a generic realization on an incidence component
projecting densely to a component of Y, and subtract the first polynomial.
When two polynomials are known, the sites they share are algebraic
over their coefficients because their difference is nonzero. Thus at
step i the a_i sites are already algebraic and the values there are
fixed. Vandermonde interpolation permits at most max(0,k−a_i) new
transcendental coefficients. At the end all s sites are algebraic and
the others cost at most n−s. The argument needs two earlier labels.
One earlier mark gives neither the location nor a known value.

This criterion tests a concrete pattern without computing derivatives.
It still loses substantial dimension while the first labels accumulate
overlap. The central open problem is to control the simultaneous
constraints on these early coefficients imposed by later labels.

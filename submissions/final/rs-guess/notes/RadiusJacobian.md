# A polynomial incidence bound using moving evaluation points

The [diffuse obstruction](RadiusDiffuse.md) concerns tests based on
marked subsets and star ranks. Here the certificate also uses derivatives
of polynomials in a solution space. The result is a necessary condition
on potential bad lists, with explicit finite constants. It does not show
that lists meeting that condition are impossible.

## What the bound excludes

Take n independent evaluation points from a set of size 2⁶⁴ in a field.
Choose any t labels with m marks each, after observing the points. Omit
sites marked by only one label. At each remaining occupied site j equate
the polynomial of each marked label to that of the first marked label at
x_j. Subtract the last polynomial from all of them. The homogeneous linear
system in the K = (t−1)k remaining coefficients is A(x)f = 0, with
polynomials of degree below k. The variables x_j are themselves allowed
to move. For a solution f define

    B(x,f) = [ ∂(A(x)f)/∂x_j ]_{j=1,...,n},
    J(x,f) = rank [A(x) | B(x,f)] − rank A(x).

In each column of B the nonzeros are confined to its site's rows and
are differences of first formal derivatives evaluated at that site.
Take the maximum J over the kernel over the algebraic closure. This
also allows every linear combination of the actual tuple lanes.

Except on an event of probability at most 2⁻²⁶⁴ per row, **every** such
marked sample has maximum J strictly below c, with the singleton minimum
in the last column. A singleton means a site with exactly one sampled mark.

| Layer | n | k | m | t | c | Minimum singletons |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 52,605 | 1,003 | 11,403,264 | 0 |
| L1 | 3,801,088 | 1,556 | 4,622 | 1,998 | 2,128,610 | 0 |
| L2 | 2,752,512 | 101 | 256 | 30,536 | 2,091,910 | 412,877 |

This reaches the numerical 13/11/8 thresholds **only if** a large list
forces such a sample with J at least c. No such implication is assumed
or proved. In particular the middle row is still above the 10-draw
threshold of 2,354 marks.

## Counting proof

Fix the incidence pattern, r = rank A, and c evaluation columns that
are independent modulo the image of A at a witness. Fix all other
evaluation points arbitrarily. We bound the number of grid values of
these c coordinates admitting a witness. All auxiliary algebra can be
performed over an infinite algebraically closed extension, in the same
characteristic.

Choose a generic affine slice f = b + L u, with u having r entries.
For a fixed grid point of rank r, A L has full column rank generically.
The affine slice intersects the kernel in exactly one point, rational
in the slice parameters on a suitable minor chart. The requirement
that the selected evaluation columns remain independent modulo A at
that intersection is a nonempty open condition. To see nonemptiness,
take b equal to the given witness and choose L transverse to the kernel.
There are finitely many grid points, so the slice can be chosen once
for all qualifying points. The resulting Jacobian in u and the c free
evaluation variables has full column rank r+c at these points. Take
r+c generic linear combinations of the equations, simultaneously
retaining that rank at each point. Neither operation requires a union
over matrix minors.

For an integer W ≥ 2 substitute u_i = v_i^W + v_i + a_i. The univariate
map before translation has nonzero formal derivative even when the
characteristic divides W. Choose the translations to avoid its finitely
many critical values for all required fibers. Each solution lifts to
W^r distinct nonsingular solutions. Every substituted equation has
total degree at most W+k−1, because the coefficient variables enter
linearly and the evaluation variables have degree at most k−1. Thus
the number of qualifying grid points in this fiber is at most

    (W+k)^(r+c) / W^r ≤ (W+k)^c (1+k/W)^K.

For completeness, the elementary root count used here follows by
perturbing equation i by adding ε times its i-th variable to the power
W+k. Every nonsingular solution lifts to a formal power series solution
by solving at each successive coefficient with the same invertible
Jacobian. Distinct constant terms give distinct solutions over the field
of Laurent series. In the quotient by the perturbed equations, every
monomial with any exponent at least W+k reduces to terms of lower total
degree. The quotient therefore has dimension at most (W+k)^(r+c).
Evaluation at finitely many distinct solutions gives independent
functionals by polynomial interpolation, proving the bound.

If Q is tm minus the singleton minimum, the pattern uses at most Q
cells out of nt. The number of choices is at most (e nt/Q)^Q, by
weighting the binomial sum with (Q/(nt))^i. The pivot columns have
at most 2^n choices and r has K+1 choices. The probability is at most

    (2.72 nt/Q)^Q · 2^n · (K+1) · (W+k)^c · (1+k/W)^K · 2^(-64c).

No count of label identities is required. The t labels are local to
the matrix. Run `python radius_jacobian.py` for integer checks using
W = 54,210, 2,272 and 149. The resulting negative log probability
bounds in bits are 7,972,847, 1,989,085 and 1,725,930 respectively.

## Why maximum J matters

Let U be the left kernel of A. A matrix with rows a basis of U
multiplied by B has rank J. Its rows are the derivative constraints
on allowable infinitesimal changes of the domain after varying the
coefficients. The exceptional case is a pattern admitting many changes
of the evaluation points that can be absorbed by rechoosing coefficients.
Counting only the number of rows of A does not give a lower bound on
this rank. Constant kernel vectors or differences with repeated roots
can have zero derivatives on many sites. One needs an argument about
the entire kernel, or a further counting argument for the low-rank
stratum.

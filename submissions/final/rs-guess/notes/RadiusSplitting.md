# A polynomial basis test for the trimmed samples

Take the 13/10/8 targets and common-table hypotheses of
[RadiusOccupancy](RadiusOccupancy.md), including the **coverage**
condition in its second table. On that same good domain event every
oversized list forces a trimmed sample as in the table below. Its
local planes are the ones from the variation argument there. The
conclusions here are deterministic once the dependency bound holds.

| Layer | k | t | Coverage | Dependencies B | Minimum spread | h | Dimension at h moments | s | Dimension through power s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| L0 | 24,838 | 1,282 | .870 | 138,187 | 432 | 128 | 60,928,010 | 2 | 49,429,111 |
| L1 | 1,556 | 6,001 | .820 | 60,411 | 41 | 32 | 55,758,411 | 8 | 8,288,993 |
| L2 | 101 | 36,358 | .790 | 24,159 | 3 | 2 | 210,076,726 | 16 | 50,265,137 |

The spread refers to basis degrees after removing one constant
direction. In particular a pattern for which these degrees are
balanced to within two on every such realization cannot witness any
row. The last two dimensions are lower bounds on two spaces of
rational matrices. They count scalar coefficients over the field of
the realization, not independent matrices over its rational function
field. They impose additional tests on any attempted construction.

## The basis

Work over an algebraically closed coefficient field at the generic
point of the trimmed component. Use one scalar polynomial f_i for
each label, forming a column f. At a retained site j let I_j be the
hit labels, c_j their number and L_j the local plane on those labels,
containing the constant vector. Write x_j for its location. Consider
the full module of polynomial columns v(Z) of length t satisfying

    v(x_j) restricted to I_j belongs to L_j for all j.

Keep the common polynomial direction here. There are
T = Σ_j (c_j−2) ≤ (t−1)k independent scalar restrictions on
unbounded-degree columns by interpolation. The module contains the
product of the site factors times every polynomial column and is
free of rank t over the univariate polynomial ring. Choose a basis
matrix V with least total column degree. The leading column vectors
are independent by the degree-reduction argument of
[RadiusTangent](RadiusTangent.md). Thus a combination has degree the
largest degree among its summands. Let d_i be the column degrees.
For sufficiently large l the dimension of columns of degree below l
equals both tl−T and Σ_i(l−d_i), so Σ_i d_i=T. There is at least one
degree zero since the all-ones vector belongs to the module.

At degree below k the nullity is Σ_i(k−d_i)₊. Subtracting the k
common directions gives precisely the anchored nullity. The exact
dimension of the space of dependencies is therefore

    T − tk + Σ_i(k−d_i)₊ = Σ_i(d_i−k)₊.

Remove one zero degree. The total deficit below k of the remaining
degrees is at least their total excess, which is at least B. If
their spread is u+v with minimum k−u and maximum k+v then both
u and v are positive. Counting indices below and above k gives
t−1 ≥ B/u+B/v ≥ 4B/(u+v). This proves the spread column.

There is also a gap restriction between consecutive ordered degrees,
including the removed zero. Multiplication coordinate by coordinate
by f preserves the module since f is constant on every hit set at
its site. A gap larger than k−1 would make the rational span of all
basis columns below the gap invariant under this multiplication by
the degree rule. That span contains the all-ones vector and hence
every componentwise power of f. The first t powers starting at zero
are independent by Vandermonde since the labels are distinct. This
contradicts a proper gap. This upper bound on individual gaps still
permits the indicated spreads over many consecutive degrees.

## Forced rational matrices

In each space every matrix has the form

    A(Z) = Σ_j C_j / (Z−x_j).

* At j the only possible nonzero entries of C_j have row outside
  I_j and column inside I_j. Each row on I_j annihilates L_j.
  In particular every diagonal entry of A vanishes identically.
* For every two matrices A and D in the space, A(Z)D(Z)=0.
  They all kill every module column of degree at most k, including
  f and the constant column.
* In the first space Σ_j x_j^a C_j = 0 for 0 ≤ a < h.
  The second space keeps one such moment and also kills the
  coordinatewise powers of f through s. These two choices can use
  the same basis. The stated dimensions need not hold for their
  intersection.

To see this, write v_i for column i of V and r_l for row l of
its inverse. Row r_l has growth O(Z^(−d_l)) at infinity by leading
column independence. All its finite poles are simple and confined
to the sites, since multiplying each coordinate vector by the
product of the distinct site factors gives module columns. At j
the residue annihilates every allowed evaluation vector since r_l
times any module column is polynomial. Arbitrary allowed evaluations
there are possible by interpolation. Thus its residue is supported
on I_j and annihilates L_j.

Choose i with d_i≤k and l with d_l>k. Take all matrices

    P(Z) v_i(Z) r_l(Z),     deg P < d_l−d_i−h.

Use the zero polynomial alone for nonpositive thresholds. These
spaces add directly by conjugating by V. Their products vanish by
the disjoint choices of indices. They annihilate all module columns
of degree at most k by the degree rule. Their decay O(Z^(−h−1))
gives the claimed moment identities. If there are a low and b high
columns, then Σ_cross(d_l−d_i) is a times total excess plus b times
total deficit. Each total is at least B. This gives dimension at
least tB−h floor(t²/4).

The hit-by-hit block of the residue at j lies in the tensor product
of L_j with its annihilator. Killing that block costs at most
2(c_j−2) dimensions. Paying at all sites leaves dimension at least

    tB − h floor(t²/4) − 2(t−1)k.

In particular the remaining residues themselves give independent
data, since a matrix with zero residues is polynomial and decays
at infinity.

For the second space take h=1. For each exponent e from 2 through s,
multiplication of A by the componentwise e-th power of f has no
finite poles. Every residue annihilates that power at its site by
the marked agreements. The result is a polynomial column of degree
at most e(k−1)−h−1. Killing it costs at most t(e(k−1)−h) dimensions
for the displayed parameters. Subtracting all these costs gives the
last column.

Run `python radius_splitting.py` for the integer comparisons and
the underlying occupancy checks. The conditions concern generic
polynomial realizations. A proof that these matrix spaces cannot
exist for the required samples is still missing, as is an exclusion
of lists below the coverage thresholds.

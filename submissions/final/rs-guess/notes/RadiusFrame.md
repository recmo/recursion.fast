# What survives restriction of the quadratic equations?

[RadiusResidues](RadiusResidues.md) proves independence on the full
coefficient space. There is a sharp obstacle to carrying that result
over to the space H of admissible first variations. In the two
balanced sample sizes **every stress quadratic can vanish identically
on H** even with simple roots, exact mark counts and millions of
independent stresses. These examples use chosen locations. A separate
random-domain estimate below rules out their mechanism and forces
high affine rank on the same samples as the residue bound.

## A random-domain restriction

Use n independent draws from any 2⁶⁴ distinct field elements. Consider
any t distinct scalar polynomials of degree below k and any sites where
at least two of them agree. Affine rank is the dimension of the span
of their differences from the first polynomial, over the algebraic
closure, treating coefficients as vectors. Except with probability
at most 2⁻²⁸⁰ per row, occupying at least s sites forces the last
column. The polynomials and the occupied sites can follow the draws.

| Layer | n | k | t | s | Minimum affine rank |
|---|---:|---:|---:|---:|---:|
| L0 | 14,155,776 | 21,734 | 934 | 11,300,000 | 285 |
| L1 | 4,980,736 | 1,362 | 5,242 | 4,000,000 | 323 |
| L0 | 14,155,776 | 21,734 | 16 | 195,608 | 3 |
| L1 | 4,980,736 | 1,362 | 16 | 12,260 | 3 |

This also applies after any scalar projection of tuples preserving
distinctness. In particular it holds for the projection chosen to
preserve unequal slopes. There is no assumption on mark frequencies
in this estimate.

### Exposure with a low-dimensional coefficient parameterization

Subtract the first polynomial. For rank at most r, choose r of the
other labels spanning the differences, padding with additional labels
if necessary. Take as parameters their coefficients and the scalars
expressing each remaining label in them. There are

    d = r(k+t−1−r)

parameters. At a fixed location a pair equality has degree at most
two in them. Fix s sites and one pair per site before exposure.

Start with affine parameter space over the algebraic closure. At
each step keep a list of irreducible varieties covering all surviving
solutions. Drop components having no separating point, where a
separating point means that all t polynomials are distinct. If a
new equality is identically satisfied on a remaining component,
carry it over. This branch has conditional probability at most
p₀=(k−1)/2⁶⁴ by evaluating at any one separating point chosen
before the draw. Otherwise take the irreducible components of the
intersection. Their dimensions drop by at least one and their total
degree is at most twice the old degree by the affine hypersurface
bound in [RadiusDimension](RadiusDimension.md).

For any fixed sequence of carry and drop decisions, sum degrees
over components taking that sequence. Conditional expectation and
linearity give at most 2ⁱ p₀^(s−i) in expectation for i drops.
Different components can make different decisions at a single
draw. No independence between those decisions is required. Any
nonempty surviving component contributes at least one and i ≤ d.
The total failure probability is therefore at most

    2ᵗ binom(n,s) binom(t,2)^s 2^(s+d) p₀^(s−d).

Use r one below each proposed rank. Bound binom(n,s) by the smaller
of 2ⁿ and (3n/s)^s. The directed negative log bounds are 1,650,023,
119,724, 4,435,179 and 284,252 bits respectively.

## Simultaneous high affine rank and active residues

Use the balanced L0 hypotheses, slopes and notation of RadiusResidues.
Each row admits a sample of 934 distinct labels with a family having
affine rank at least 285 and the following lower bounds simultaneously.

| Frequency tolerance | Maximum R | Simple residue image dimension | Active simple sites |
|---:|---:|---:|---:|
| .001 | .00005 | 1,584,920 | 226,418 |
| .001 | .00010 | 946,113 | 135,159 |
| .001 | .00015 | 394,960 | 56,423 |
| .010 | .00007 | 676,766 | 96,681 |

The joint exception probability is at most 9 · 2⁻²⁸⁰ for these
four rows together. Use four paired trials, four fixed-pattern
trials with the new open condition, and the first rank estimate.

Let S count sites with at least two sampled hits. Changing one
slot changes S by the difference of counts of marks with exactly
one other hit. For one label this count is the difference of the
counts with at least one and at least two other hits. Write Δ₁,Δ₂
for the ranges of these two binomial tail probabilities over the
frequency interval, with t−1 other draws. As for the shortfall in
RadiusResidues, the respective variances after division by m are
at most (ρ+Δᵢ²)/4. Twice their sum bounds the variance of the
difference. Resampling gives

    Var S ≤ tm² (ρ + (Δ₁²+Δ₂²)/2).

Use Chebyshev below 11,300,000 with the old lower bound on E S.
The score in dimension units is at most 2n because the log prior
is nonpositive and F>32 bits. Dropping smaller samples thus costs
at most 13,712, 27,321, 40,930 and 37,006 respectively in expected
score. The check for repeats still applies. Every remaining distinct
sample has rank at least 285 outside the rank exception. Impose this
open condition in the generic slice along with the old bound on
residues. This proves the joint statement.

## Why quadratic independence on H needs more hypotheses

Here is a construction over the algebraic closure in characteristic
two. Each label marks exactly m sites against one common value table.
All occupied sites have four hits with pairwise distinct slopes.
Leftover labels use singleton sites. The dimensions refer to the full
test matrix with T rows from [RadiusQuadratic](RadiusQuadratic.md)
and one label anchored.

| k | m | t | Occupied sites | T | dim H | Stress dimension |
|---:|---:|---:|---:|---:|---:|---:|
| 21,734 | 48,902 | 934 | 11,345,264 | 22,690,528 | 3,890,502 | 6,303,208 |
| 1,362 | 3,065 | 5,242 | 4,009,020 | 8,018,040 | 1,349,034 | 2,228,832 |

On both rows the entire stress space has zero quadratic restriction.
These are examples at the sample sizes only. They neither give
lists of size 2⁷⁷ nor satisfy the random-domain conclusions above.

### Sixteen labels

Use the sixteen points of the affine plane over GF(4). Use the four
parallel classes of lines of finite slope, each with four lines of
four points. In homogeneous coordinates change chart by the matrix

    24  60  60
    50  19  29
    19  49   1

in the GF(64) representation of radius_quadratic.py. Divide by the
last coordinate to obtain pairs (a_i,b_i). Each line L has a distinct
parameter x_L with a_i+x_L b_i constant on it. All b_i are distinct.
For each L let R_L be the two independent tests on its four entries
annihilating the constant and b vectors. Order classes by the
subfield elements in increasing integer representation. The finite
checker verifies the following facts.

* The common kernel on sixteen entries for the first two classes
  has basis 1,a,b,w. Some test on each third-class line is nonzero
  on w.
* For arrays u,v the equations R_L(u+x_L v)=0 on all sixteen lines
  have dimension eight. They are generated by independent copies
  of 1,a,b in each array and by the two arrays of pairs
  a_i(a_i,b_i) and b_i(a_i,b_i).

Take independent generic polynomials A,B,C of degree at most
d=k−1. Use f_i=C+a_i A+b_i B. Each line gives d distinct simple
roots of B+x_L A, with A nonzero there and no overlap between
lines. These open conditions hold, for instance, with A=1 and
B=Zᵈ+γ avoiding the finite set of line parameters since d is odd.
At each selected root mark the four labels of the line. Their
slope differences are nonzero multiples of (B+x_L A)'.
The linear tests at this site are exactly R_L on the values of
the variations.

Use every root on the first two classes, r=m−2d−1 roots on each
third-class line and one on each fourth-class line. These give m
marks per label. We have r≤d and 4r≥k+2.

### Selecting the third-class sites

On the first two classes the vector of variation polynomials V
satisfies R_L V divisible by B+x_L A. The degrees are at most d,
so each entry of R_L V belongs to span(A,B). Work modulo that
span in the polynomial space. The first kernel calculation gives

    V = 1 P₀ + a P₁ + b P₂ + w P + A u + B v

for scalar polynomials of degree below k and constant vectors u,v.
On each third-class line a test nonzero on w therefore requires
P(z)=c_L A(z) on every selected root z, for a scalar c_L.

Choose the roots to force P in span(A,B). In the k+4 variables
P and the four c_L, impose these evaluations one at a time. While
the conclusion fails, some solution has P outside the span. On
**any** line with remaining quota some unused root violates its
equation for this solution. Otherwise P−c_L A is divisible by
B+x_L A, forcing P into the span. Adding that root reduces dimension
by one. A two-dimensional family always survives, taking P=αA+βB
and c_L=α+βx_L. Thus at most k+2 selections suffice. Fill the
remaining quotas arbitrarily. This proves existence with no
assumption that arbitrary subsets interpolate.

Absorb w P into A u+B v. The remaining tests reduce to the second
finite kernel calculation since each line has a selected root.
Consequently the full variation space before anchoring has dimension
3k+2. Its directions are arbitrary changes of A,B,C together with
the two infinitesimal denominator changes of the chart. Independence
follows from the checked independence modulo the six affine arrays
and independence of A,B.

### All variations extend

Every such tangent vector extends to a formal path. Vary A,B,C
linearly in a parameter τ and simultaneously replace the coordinate
pair of each label by

    (a_i,b_i) / (1 + τ (α a_i + β b_i)).

The first derivative realizes the desired denominator changes.
This projective map preserves collinearity. Each line parameter
therefore varies formally, and each selected root lifts order by
order since its initial derivative in Z is nonzero. The linear
coefficient at each successive order is that same nonzero derivative.
Thus all marked equalities persist. In particular every first
variation extends through order two. At a simple root the second
order equality, summed against a stress, cancels the second
coefficient change by the moment identities and the second root
change by the slope relation. The remaining term is precisely
the stress quadratic, so it vanishes on H.

Take floor(t/16) blocks with independent generic data and fresh
locations. The remaining labels have arbitrary polynomials and
m singleton sites each. There is room within n by the checker.
Anchor by subtracting one label, losing k dimensions. With b blocks
and j remaining labels the rank is b(13k−2), dim H is
b(3k+2)+(j−1)k, and T=8mb. The affine rank per block is at most
two. The local random-domain estimate excludes every such block,
including on L1 where adding up those affine dimensions alone
would give a weak bound.

Run these commands with assertions enabled in this directory.

    python radius_frame.py
    python radius_residues.py

A remaining question is whether high affine rank and the exclusion
of dense low-rank subfamilies force a dimension loss on H. The
example shows why counting independent ambient equations alone
does not answer it. No ordinary decoding threshold changes here.

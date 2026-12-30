# Forcing dependencies onto simple roots

This addresses the last issue in [RadiusSlopes](RadiusSlopes.md)
under additional regularity assumptions. The result concerns the
balanced L0 target, n = 14,155,776 sites, degree below k = 21,734,
m = 48,902 marks per label, list size above 2⁷⁷. Use independent
uniform locations from 2⁶⁴ distinct elements in characteristic two,
requiring distinct locations on the union of marks. All choices of
labels, table and marks can follow the draws.

Let y_j be the fraction of labels marking j, p=m/n, q_jl the fraction
marking both j and l, and r_jl the correlation of their indicators.
As in [RadiusCovariance](RadiusCovariance.md), put

    R = Σ q_jl max(0,r_jl) / m².

Assume |y_j/p−1| ≤ δ at every site and R ≤ ρ. These are substantial
restrictions. For example the diagonal alone contributes 1/m to R.

Except with probability at most 8 · 2⁻²⁸⁰ over the evaluation draws,
each qualifying list forces a sample of 934 distinct labels with a
realization family as in [RadiusStress](RadiusStress.md). At a simple
site some two marked slopes differ. In the stress space, restrict
the residue arrays to just the simple sites. The table lower-bounds
the **dimension of the image** and the number of sites on which it
is nonzero. The same sample works for every choice of local bases
and every choice of min(K,T) test rows as in RadiusStress.

| δ | ρ | Slope collision below | Image dimension | Active simple sites |
|---:|---:|---:|---:|---:|
| .001 | .00005 | .485 | 1,598,632 | 228,376 |
| .001 | .00010 | .490 | 973,434 | 139,062 |
| .001 | .00015 | .495 | 435,890 | 62,270 |
| .010 | .00007 | .520 | 713,772 | 101,968 |

An active site admits some stress with nonzero residues there.
Over the infinite coefficient extension a single stress can also
be nonzero at every active site, by avoiding finitely many proper
subspaces. The count of active sites does not specify their identities.

## The kernel of restriction

Set t=934 and K=(t−1)k. For a sample write C_j for site occupancy
and T=Σ(C_j−2)₊. Let N_i count marked sites of label i with
occupancy at least three and all marked slopes equal. A stress
vanishing on simple sites has its i-th row confined to these N_i
locations. Its k moment conditions are independent up to the number
of available columns by Vandermonde interpolation. Thus the kernel
dimension is at most

    L = Σ_i (N_i−k)₊.

This bound drops all cross-label restrictions. At generic points
of a realization family we use the same test planes as in
[RadiusQuadratic](RadiusQuadratic.md), spanned locally by the
constant and the first nonzero vector of difference coefficients.
The row moment conditions also hold for the anchored label by
summing all others.

We first bound L on the actual tuple sample. Take a uniformly
chosen label U and t−1 independent uniform other draws, with
replacement. Conditional on a hit at j denote its slope-class
fractions by p_jc and put γ_j=Σ_c p_jc². The third column of the
table bounds γ=Σ y_j γ_j/m by the paired trial of
[RadiusQuotient](RadiusQuotient.md). Run that trial once at each
row's parameters with its 850 slots.

## Averaging over possible witnesses to equal slopes

At a mark j of U, suppose c others hit, of whom g have U's slope.
Use Z_j=0 for c<2 and otherwise set

    Z_j = g(g−1)/(c(c−1)).

Let Z be the mean over U's m marks. Then N_U/m ≤ Z. With
H_i(y)=Pr[Bin(i,y)≥2], l=p(1−δ), h=p(1+δ), u=H_{t−1}(h),

    E[Z | U] ≤ u G(U),       G(U) = Σ_{j marked by U} γ_j / m.

Indeed given the hit count, the expected fraction of ordered pairs
matching U is the square of its class fraction, at most γ_j.
Consequently E G=γ. We will apply the positive part to

    X = Z − E[Z | U] + u G(U),

which dominates Z and has variance E Var(Z | U) + u² Var G.

For any region of sites the variance of its mark count equals
that of its complement because every label marks m sites. Sum
the two variances and discard negative covariances. The diagonal
sum is at most m. Off diagonal, positive covariances are at most
h r_jl, and there q_jl ≥ l². Hence the normalized variance is
at most

    V = (1/m + (ρ−1/m) h/l²)/2.

This applies also to G. Write the weights γ_j as an average of
indicators of their upper level sets and use convexity of variance.

For the other term, add one draw to the c already present at a site.
The three possible outcomes are miss, matching hit and other hit.
The range of the new fraction is at most w(c), where w(0)=0
and w(c)=2/(c+1) for c≥1. For c≥2 the miss value lies between
the hit values, whose difference is 2g/(c(c+1)). At c=1 use
the range one.

For clarity, fix U and expose the other draws in order. The
covariance of Z_j and Z_l is a sum of expectations of products
of their martingale differences. Given the past, the summand uses
the covariance over the current draw of the two conditional means.
Represent each conditional mean by averaging over the future draws.
Use independent futures on the two sides by bilinearity. For fixed
futures subtract each miss value. A function of range at most one
after this subtraction is a mixture of signed event indicators on
hits, with total absolute weight at most one. This follows by
integrating positive and negative level sets since zero is in the
range. The absolute covariance of two such indicators is at most
max(q_jl,y_j y_l), by bounding the intersection and the product
separately. Multiply by the two ranges. Cauchy bounds the expected
product of ranges by

    W = sup_{l ≤ y ≤ h} E w(Bin(t−2,y))².

Here l in the supremum is the lower frequency endpoint. The argument
also works on the diagonal. Summing and averaging over U weights the
site pairs by q_jl/m². Since max(q_jl,y_j y_l) ≤ h²+h max(0,r_jl),

    E Var(Z | U) ≤ (t−1) W (h² + hρ).

The checker bounds W by using h for each hit factor and 1−l for
each miss factor through count 20. A union bound over 21 hits
pays for the tail. With x equal to u times the third column minus
k/m, Cauchy on the absolute deviation from k/m gives

    E L ≤ tm (x + sqrt(x² + u² V + (t−1) W (h²+hρ)))/2.

## The sample and the family

Use the directed prior score of RadiusStress divided by F with the
281-bit fee, subtracting (K−T)₊. Bound the mean number of occupied
sites of multiplicity at least two below by n H_t(l) and their
mean total marks above by tm(1−(1−h)^(t−1)). The convexity
argument there still gives E T ≥ K.

For the expected shortfall improve the variance estimate. Resampling
one slot changes T by the difference of two counts of marks with
at least two hits among the other t−1 labels. Each count divided
by m has variance at most

    v = (ρ + (H_{t−1}(h)−H_{t−1}(l))²)/4.

Conditional on the resampled label, the increasing indicator
covariance argument of RadiusCovariance gives ρ/4 after averaging.
The conditional means lie between the two binomial probabilities.
Given the other labels, the two resampled counts are independent
copies, so half the mean squared difference is at most m²v by
total variance. The independent-coordinate variance inequality
gives Var T ≤ tm²v and E(K−T)₊ ≤ m sqrt(tv)/2.

Subtract L and also the tail cost J=Σ(C_j−9)₊ from the score.
Its expected tail cost is at most n E(Bin(t,h)−9)₊. The directed
lower score and rounded upper debits in row order are

| Score | L | J |
|---:|---:|---:|
| 2,792,113 | 1,157,538 | 35,943 |
| 2,791,023 | 1,781,646 | 35,943 |
| 2,790,186 | 2,318,353 | 35,943 |
| 2,730,570 | 1,978,354 | 38,444 |

The one bit above 280 covers repeats as in RadiusStress. Thus a
distinct sample attains the claimed difference with the 280-bit fee.
Use a separating scalar projection preserving all nonzero slope
differences. For each fixed pattern apply [RadiusForce](RadiusForce.md)
on the open locus where the lower score with the 280-bit fee minus
L and J reaches the table threshold. Indeed L cannot increase on
preserving the unequal slopes of any given realization, and all
other terms depend only on the pattern. This is a union of open
conditions. The generic slice can meet it at every counted grid
point, without naming the active sites. Charge one prior trial per
row in addition to the four paired trials above.

At the generic point the stress dimension for any retained rows
is at least d_coeff−(K−T)₊. Its projection to simple sites therefore
has dimension at least the indicated difference plus J. Each active
site can carry at most C_j−2 dimensions, at most seven plus that
site's contribution to J. This proves both columns.

## Independence of the ambient quadratic equations

There is a separate deterministic fact for any such family. On
the full anchored coefficient space, the map taking a stress to
the polar form of equation (2) of RadiusQuadratic is injective.
This even holds when all the roots used by a stress are multiple.

Use the notation a,b,e of that equation at a site x with nonzero
residues. Some label i outside a,b has nonzero residue there,
since the two plane columns on a,b are independent. Work first
without anchoring. Choose a variation v only on i, equal to

    product over y shared by i and b of (Z−y)^(e_y).

Here e_y is the minimum order at y of a nonzero marked difference.
The product divides the nonzero polynomial f_i−f_b, so its degree
is below k. Choose a variation w only on b, using the same product
with x omitted. All tests are invariant under subtraction of the
first label's variation from every label, so both vectors may be
anchored afterwards.

At any other shared site both variations vanish in value, so both
outer linear factors w_{e_y} in the polarization vanish. At a
site missing either label one of the variations contributes zero.
At x the principal part from v is zero since it misses a and b.
The polar value is therefore

    w_e(w) λ_ix v_i[e] ≠ 0.

This proves injectivity and gives at least the tabulated number of
independent ambient polar forms from stresses independent on the
simple sites. The two test variations need not lie in the linear
space H of RadiusQuadratic. Independence after restriction to H
and the dimension of a common isotropic subspace remain open.
This result alone gives no reduction in ordinary draw count.

Run `python radius_residues.py` with assertions enabled in this
directory to check all four rows.

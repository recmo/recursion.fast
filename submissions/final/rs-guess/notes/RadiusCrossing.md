# A dependency test with no coverage hypothesis at 64,000 marks

Take n = 12,582,912 independent draws from a set of 2⁶⁴ distinct
field elements in characteristic two. Let k = 24,838 and m = 64,000.
As in [RadiusOccupancy](RadiusOccupancy.md), use distinct polynomial
tuples of degree below k marking m agreements each against a common
table. Require distinct evaluation points on the union of marks.
All choices can follow the draws.

Except with probability at most 17 · 2⁻²⁸⁰, every list larger than
2⁷⁷ forces the following sample of t distinct labels, 10 ≤ t ≤ 700.
There is **no coverage, overlap or frequency condition**. This applies
also at 67,322 marks by first deleting arbitrary surplus marks.

Discard singletons. Write s for the number of multiply hit sites,
c_j for their occupancies, T = Σ(c_j−2) and K = (t−1)k. Protect
**any two hits at each such site**. Keep the protected hits and
a uniform subset of min(T,K) of the T other hits across all sites.
For every protection choice, all but at most a fraction 2^(−tm/200)
of these subsets satisfy both conclusions below.

* At the actual locations and for every separating scalar realization
  of the trimmed pattern, the ordinary augmented Jacobian of
  [RadiusJacobian](RadiusJacobian.md) has at least tm/360 independent
  row dependencies. For fixed protected hits, choose one of the two
  as reference. These are row restrictions of a common Jacobian when
  using the same full realization. If the protected slopes differ
  at every site, pivot out the s location columns on the protected
  comparisons. The remaining matrix has at most K rows and K columns
  and still has at least tm/360 independent dependencies. The augmented
  conclusion also holds with slope ties, when this elimination may fail.
* At the generic point of every separating component through a
  realization over the observed locations, the plane tests of
  [RadiusStress](RadiusStress.md) have at least tm/360 independent
  dependencies on at most K rows. This works even for inseparable
  locations. The rational rank of the residues is at least
  ceil(tm/(360(m−k))). By [RadiusSplitting](RadiusSplitting.md)
  the basis degrees after removing one constant direction have
  spread at least 712.

If T ≤ K there is only one possible subset and it passes. The same
sample works for every protection choice. The exceptional subsets
may depend on that choice. This is a necessary condition, not an
exclusion of all large lists. In particular it gives no bound on
the dimension of dependencies that can actually occur.

## One good event per sample size

Use binary logs. Let p=m/n, a=k/m, W=4096, F=52, q=tp/10 and r=5/t.
Independently per site, assign the empty description mass 1−q and
each specified mask of size c≥2 mass q r^c (1−r)^(t−c). Discard
the unused mass. By [RadiusMultidegree](RadiusMultidegree.md), for
each pattern H and each integer D from 0 to n, the indicator of
a realizing component of projection dimension at most D multiplied by

    prior(H)/(n+1) · 2^(−FD) ∏_{occupied j} 2⁶⁴/(W+(k−1)(c_j−1))

has expectation at most prior(H)/(n+1). Here the c_j in the product
are the retained occupancies. Use anchored scalar polynomials after a
separating linear projection. The sum over all H,D is at most 2²⁸⁰
on the good event. Use a union bound over the 17 distinct t values
of the certificate. No additional event depends on a sample, choice
of protected hits or list.

For c≥2,

    64−log(W+(k−1)(c−1)) ≥ 48.65−.47(c−2).

Check c=2,3,4 directly and bound successive degree ratios by 4/3
thereafter. Define

    A = 48.65 + log(q/(1−q)) + 2 log r + (t−2) log(1−r),
    B = .47 − log(r/(1−r)),       β = 1.49.

Write U=min(T,K). There are binom(T,U) distinct retained patterns
for any fixed protection choice. Their log count is at least β(T−U).
Indeed T ≤ (t−2)m by removing two complete sample slots before
bounding excess. If T>K, distribute T−K extras over t−1 blocks with
k positions each, adding at most m−k extras to each. Choose k
positions within each enlarged block. By concavity of log binom(k+j,k)
in integer j, each block earns at least βj since log binom(m,k)
≥ β(m−k).

For the sample define the score

    S = n log(1−q) + A s − B K + β(T−K)
        − (52−B−β)(K−T)₊ − 304.                               (1)

Suppose S ≥ .15tm. A trim is bad if a separating component over
the observed locations has projection dimension D < K−U+tm/360.
For each bad trim use that D in the good-event sum. The log weight
is at least

    n log(1−q) + A s − B U − 52(K−U+tm/360) − 24.

Thus the fraction of bad trims is at most 2^(−S+52tm/360),
at most 2^(−tm/200). This argument can be applied separately
for every protection choice on the same good event.

At a good trim, every such component has dimension at least
K−U+tm/360. Its ambient space has K+s coordinates. At each
realizing point its tangent space lies in the kernel of the
augmented Jacobian, which has s+U rows. The kernel dimension
is at least the component dimension, proving the first conclusion.
For the second, the occupied locations are algebraic over the
coefficients by separation. The generic coefficient transcendence
degree is therefore at least K−U+tm/360. Apply the variation
argument in RadiusStress, then the residue and spread bounds there
and in RadiusSplitting. The spread is at least 4tm/(360(t−1)).

## Obtaining the sample

Use the full entropy maximizer of [RadiusMoments](RadiusMoments.md)
with η=1/9. Set N=2²⁰. The endpoint tests in the checker give
atoms below 1/N. For site frequencies y_j, let E_* give mass y_j/m
to j. Then E_* y ≤ a by pair overlap and N>m, and E_* (p/y) ≤ 1
by counting positive sites. For any deterministic site vector v,

    Var_w E_label v ≤ Var_* v / 9,

where the inner average is over the marks of the sampled label.

First sample t labels iid. Conditional on the other t−1 labels,
the increment of T due to the remaining label counts marks at
sites hit at least twice by those others. Apply the variance bound
to that indicator. Tensorization gives Var T ≤ tm²/36. Hence when
E T ≥ K, the mean deficit E(K−T)₊ is at most m√t/12, by bounding
the expected negative part about the mean by half the standard
deviation. Replace each repeat after its first occurrence by a
fresh distinct list member outside the original sample. Each
replacement can decrease s and T by at most m each. The largest
slope of (1) in T is 52−B and A+52 < 110, so the expected debit
is at most 110m binom(t,2)/N.

For C distributed as Bin(t,y) write

    h_t(y) = Pr[C≥2],       d_t(y) = E(C−2)₊/(ty)
           = 1−[2−(1−y)^(t−1)(2+(t−2)y)]/(ty).

Extend both by zero at y=0. The function d_t increases in y and t.
Indeed it is the mean of (1−2/(1+X))₊ for X distributed as
Bin(t−1,y) by size biasing. Also E T/(tm) = E_* d_t and
E s/(tm) = E_* [h_t/(ty)]. Choose the first crossing c in

    10, 16, 26, 41, 63, 99, 154, 240, 374, 581, 700

with E_* d_c ≥ a. It exists since T ≥ tm−2n at t=700. Every
trial t≥c has E T ≥ K. The expected repaired score divided by tm
is at least the star average of

    g_t(y) = log(1−q)/(tp) + A h_t(y)/(ty) + β d_t(y)
         − (B+β)a(t−1)/t − (52−B−β)/(12√t)
         − 55(t−1)/N − 304/(tm).

## Directed check

Run `python radius_crossing.py` with assertions enabled. For each
crossing the checker verifies on all 0<y≤1 a convex combination
of the g_t for t≥c plus a nonnegative linear combination of

    p/y−1,    y−a,    d_previous(y)−a,    a−d_c(y)

is at least .15. Omit the third term at the first crossing.
All four adjustments have nonpositive expectation. Thus some trial
has expected repaired score at least .15tm as required.

The checker uses 871 intervals across the eleven cases, bounding
h and d by monotonicity and the denominator ty from above. It
encloses powers by directed integer squaring. It rounds A down and
B up. Increasing B lowers the bound because a(t−1)/t > 1/(12√t)
for every trial. The actual checks for A+52 and positive B can
also use q≤.36, r≤.5 directly. Only the numerical certificate is
machine checked. The argument above is a paper proof.

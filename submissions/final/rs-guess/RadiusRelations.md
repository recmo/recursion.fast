# Short polynomial relations in a sample

Use the [13/10/8 sites and marked agreement targets](RadiusHarmonic.md).
Work over an algebraically closed extension E of the draw field.
The list bounds below require no frequency hypothesis. They also give
a restriction on the correction spaces of the [rank test](RadiusPivot.md).

## 1. A list bound with variable denominators

Fix rational tuples F,A₁,…,Aᵣ. Consider distinct polynomial labels
of degree below k, each marking m agreements, expressible as

    fᵢ = F + Σⱼ Aⱼ gᵢⱼ / hᵢ,       hᵢ ≠ 0,     deg hᵢ, deg gᵢⱼ < l.

The denominator can vary with the label. Poles of individual terms
at marked sites are allowed. Except with probability below 2⁻³²¹,
all such lists simultaneously satisfy the following bounds. The table,
generators and scalar polynomials may all follow the draws.

| Layer | m | r | l | List bound |
|---|---:|---:|---:|---:|
| L0 | 45,000 | 1 | 400 | 7,958 |
| L0 | 45,000 | 2 | 90 | 63,329,764 |
| L1 | 3,180 | 1 | 25 | 38,741 |
| L2 | 230 | 1 | 2 | 243,855 |

**Proof.** Put B = ⌈12n/(m−k)⌉. Induct on r, with bound Bʳ.
The points uᵢ = gᵢ/hᵢ over E(X) are distinct. A sublist of affine
rank below r has size at most Bʳ⁻¹. Indeed project onto independent
coordinates and absorb the inverse affine map into F and the generators.
This retains the denominator and the preceding row allows at least
as much degree. Rank zero means a singleton.

Suppose the bound fails. Fix two labels and discard all marked sites
where h₁ h₂ (f₁−f₂) vanishes. At most k−1+2(l−1) sites are discarded
by taking one nonzero lane. Keep w = m−k+1−2(l−1) marks per label.

At a remaining site hit by b = r+1 affinely independent points, the
determinant of their rows (hᵢ,gᵢ) is a nonzero polynomial vanishing at
the site. Indeed if it were invertible there, solve the b identities

    hᵢ fᵢ = hᵢ F + Σⱼ gᵢⱼ Aⱼ

by Cramer's rule. This makes F regular with the table value there
and every Aⱼ regular with value zero. Applying the identities to the
two fixed labels contradicts the choice of retained sites. This
argument only requires the two fixed denominators to be nonzero there.

Use [RadiusSpan §§3–4](RadiusSpan.md#3-finding-enough-independent-groups)
with v = bl, d = ⌈bn/w⌉ and T = ⌈10rn/w⌉. For clarity, if Sₜ counts
in expectation the sites whose hits span the full affine space in
a uniform t-subset, the truncated binomial deletion argument gives

    Σ_{t=r+1}^T Sₜ/(t(t−1)) ≥ (w−n/B)/r − n/T.

Each sampled label normalizes one nonzero denominator coefficient
to one. Give the choice of coefficient a uniform prior on l positions.
The determinant has X-degree below v, parameter degree at most b and
uses v−1 free coefficients per label. With W = v in the
[root ordering lemma](RadiusOrder.md#1-an-elementary-count-for-nonlinear-parameters)
the same mask prior as in RadiusSpan gives, using binary logs,

    G Sₜ ≤ 340 + t ((v−1)P + log l) + n log Zₜ,
    G = log(b! Q/(2v dᵇ)),      P = log(bQ/v),
    Zₜ = 1 + t(t−1)…(t−b+1)/dᵇ.

There is no anchor subtraction. The sum of 1/(t−1) is at most
1/r + ln(T/r). Thus the contradiction is the single inequality

    G ((w−(m−k)/12)/r − n/T)
      > 340/r + ((v−1)P + log l)(1/r + ln(T/r))
        + n (1/r + b + 1/(b+1))/((d−1) ln 2).

The [checker](radius_relations.py) verifies this with directed
rounding, T ≤ Bʳ and 258,325 trials at 2⁻³⁴⁰ apiece.

## 2. Selecting labels with no short relations

Take the whole-domain scalar coverage hypotheses of RadiusPivot §4,
including the list size above the layer cap. For tuples fix a
separating scalar projection before sampling. The selected sample can
also satisfy the following for the original projected labels fᵢ.
For each row of §1, on every r+2 labels the only solution of

    Σ aᵢ = Σ aᵢ fᵢ = 0,       deg aᵢ < l,

is zero. These are polynomial identities over E.

Indeed expose r+1 labels first. If the last coefficient is nonzero,
the last label belongs to the family in §1. Take F to be the first
label, the generators to be the other exposed labels minus F, and
divide by the last coefficient. For r = 1 the last coefficient must
be nonzero in a nontrivial relation by distinctness. For r = 2 a
zero last coefficient would already violate the triple condition.

Sample the entire ordering up to the maximum size t₁ iid before
stopping. With N labels, the probability of any repeat or relation
is at most

    (binom(t₁,2) + Σᵣ binom(t₁,r+2) Bʳ)/N < .0001.

This uses one fixed exposure order per subset. With probability at
least .001 the prefix meets the initial two-hit threshold, and the
[triple count](RadiusSpan.md#keeping-enough-triples-in-the-sample)
fails with probability below .0001. Conditioning on distinctness
leaves more than 1/4096 good orderings. Thus the original stopping
and mask multiplicity argument still applies. The additional
exceptional event for §1 is separate from those of RadiusPivot and
RadiusSpan. The relation guarantee concerns the sampled labels.
A different realization of the same mask need not inherit it.

## 3. A restriction surviving label erasures

On this sample take any matrix U of polynomial columns of degree
below d whose hit rows at each site become affinely collinear over E
upon evaluation there. This includes all short correction columns
of any one separating scalar realization. Adjoin the all-ones column.
Even after deleting any e rows, the original projected f is outside
the column span over E(X).

| Layer | d | Triple sites at least | Noncollinear before evaluation below | e |
|---|---:|---:|---:|---:|
| L0 | 256 | 22% | 16% | 17 |
| L1 | 16 | 37% | 15% | 362 |
| L2 | 2 | 47% | 28% | 2,165 |

Indeed the [two-column argument](RadiusSpan.md#two-columns-suffice)
uses only the evaluation condition. Hence more than the difference
of the two percentages times n sites have three hits whose rows
are already affinely collinear over E(X). Erasing e labels touches
at most em sites, strictly fewer. On a surviving triple, if two rows
coincide then every vector in the column span has equal entries
there. Otherwise choose a column distinguishing two of them, with
entries u₁,u₂,u₃. The nonzero row

    (u₂−u₃, u₃−u₁, u₁−u₂)

annihilates every column on this triple by collinearity. Its entries
have degree below d ≤ l for the triple row of §1. Both cases exclude
f by §2. In particular any decomposition of f into short corrections
with rational multipliers plus an arbitrary error needs errors on
more than e labels. This leaves open corrections of higher degree
spread across many labels.

For formalization the new steps are clearing the two fixed
denominators, choosing a coefficient chart per label and applying
a union bound to a pre-sampled ordering. The determinant test and
the two deletion identities are unchanged.

## 4. High-degree columns with few coefficients per label

The same sample also excludes some corrections of unrestricted degree
below k. Before the draws fix at most Q³ libraries per layer. Each
library contains at most kᵃ linear subspaces of the polynomials of
degree below k, defined over the base field and of dimension at most a.
Allow coefficients in E when using a subspace.

For U as in §3 replace the degree restriction by the following rule.
Choose one library. For each label choose one subspace from it, common
to all entries of that row of U. All these choices may follow the
sample. Adjoin the ones column separately. The original f remains
outside the rational column span after any e label erasures.

| Layer | a | Noncollinear below | h | e |
|---|---:|---:|---:|---:|
| L0 | 150 | 15% | 6 | 5 |
| L1 | 9 | 15% | 10 | 335 |
| L2 | 1 | 25% | 15 | 2,465 |

For example, take all supports of size a in a chosen basis. Each
label can use its own support. The basis itself can range over all

    (αX+β)ⁱ (γX+δ)^(k−1−i),      0 ≤ i < k,

with αδ−βγ nonzero in the base field. These are bases by invertibility
of linear substitution on homogeneous binary forms. Common scaling
does not change any support space, leaving (Q²−1)(Q²−Q)/(Q−1) < Q³
choices. This includes the monomials and allows dense coefficients
in the original variable.

### Bounding the third label

Fix one library. Call a triple of distinct labels bad if the row in
§3 annihilates f for some u₁,u₂,u₃ from that library, with the row
nonzero. Fix the first two labels. Since they differ, u₂−u₁ must
be nonzero and the third label has the form

    f₃ = f₁ + (f₂−f₁) (u₃−u₁)/(u₂−u₁).

There are at most B choices for f₃. To prove this, use the r = 1
argument of §1. Discard the at most k−1 roots of f₂−f₁. At any
remaining shared mark the determinant of the two numerator and
denominator rows vanishes by cross multiplication, even if a
denominator vanishes. Different third labels give different fractions,
so the determinant is nonzero as a polynomial.

Set w = m−k+1, d = ⌈2n/w⌉ and T = ⌈10n/w⌉. Each slot names three
spaces and specifies the three polynomials in their bases, padding
each to a coefficients. Normalize one nonzero coefficient to one.
The determinant has X-degree below 2k and parameter degree at most
two. With W = 2k the cost per slot is at most

    J = (3a−1) log(Q/k) + log(3a) + 3a log k.

Charge 192 bits once per trial for the library choice. The inequality
from §1 becomes

    log(Q/(2kd²)) (w−(m−k)/12−n/T)
      > 340 + 192 + J(1+ln T) + 10n/(3(d−1) ln 2).

### Choosing the library after sampling

The bound B applies separately to each library. To allow selection
after sampling, count disjoint bad triples in the full iid ordering.
For a fixed library disjoint triples depend on independent draws.
The probability that any library has h disjoint bad triples is at most

    Q³ (binom(t₁,3) B/N)ʰ < .0001.

This additional loss in §2 leaves probability above 1/4096. On a
good sample, for each library delete the vertices of a maximal
disjoint family of bad triples. This costs at most 3(h−1) labels
and hits every bad triple for that library.

Finally the two generic column combinations of §3 still belong to
the chosen row spaces. Their determinant has degree below 2k. The
same root count with W = 2k bounds the number H of noncollinear sites
before evaluation by

    H log(Q/(4k binom(t₁,3)))
      ≤ n + 340 + 192 + t₁(2a log(Q/k) + a log k).

This gives the second numerical column after a. If q is the triple
fraction in §3 and p the upper bound here, then
(e+3(h−1))m < (q−p)n. Even after both deletions there is a surviving
collinear triple. Coincident rows there contradict distinctness of f.
Otherwise a distinguishing column gives a bad triple, a contradiction.

The checker verifies both root counts and the disjoint-triple bound.
The 240,545 additional trials, including the two-column tests, cost
less than 2⁻³²² in total. The only new sampling lemma for formalization
is independence on disjoint subsets of an iid product. Arbitrary dense
row spaces chosen outside the prescribed libraries remain open.

## 5. A whole-list bound without a coverage hypothesis

The same libraries give a list bound at the original degree on all
three domains. Take scalar labels f. Suppose there exists a polynomial
matrix U as in §4 on **all** labels, with hit rows affinely collinear
after evaluation at every marked site. Suppose f lies in the E(X)
column span after adjoining the ones column. Then the list has size
at most nB, below 2⁴⁰. No assumption on mark frequencies is needed.

| Layer | List bound nB | C | T | W |
|---|---:|---:|---:|---:|
| L0 | 106,393,239,552 | 2¹² | 2¹² | 12,000 |
| L1 | 203,114,414,080 | 2¹⁶ | 2¹⁴ | 750 |
| L2 | 639,251,251,200 | 2¹⁸ | 2¹⁷ | 48 |

**Independent hits.** Assume a finite list of size N > nB. The
rows of U are distinct over E(X) since f separates them. On the
line through two rows choose one column distinguishing the two.
Every other row on the line has the affine coordinate given by
this column, so the corresponding label satisfies the fraction
formula in §4. That formula includes the defining two labels by
repeating either column entry as u₃. Thus the whole line has at
most B labels. The same proof below only needs this line bound
and distinct rows, even without the span hypothesis.

Let Sₜ be the mean number of sites with three affinely independent
hit rows over E(X) in a uniform t-subset. Until three successes, the
conditional probability that the next label marks the site and
enlarges the affine span is at least (y−B/N)₊ for site frequency y.
All previously sampled hits are already in the span. As in §1,
truncated binomial deletion gives

    Σ_{t=3}^T Sₜ/(t(t−1)) ≥ (m−nB/N)/2 − n/T > (m−1)/2 − n/T.

**Counting the determinants.** Use two generic column combinations
as in §3. They take values in the prescribed row spaces and retain a
nonzero determinant for one triple at every successful site. Each
determinant vanishes after evaluation. For a sample with at least
one success, write the two columns as a matrix with a·t rows and two columns of scalar
coefficients in the padded row bases. It has rank two. Apply an
invertible constant change of the two columns to set two rows of
this coefficient matrix to the identity. Specify their indices in
at most (aT)² ways, leaving 2at−4 parameters. A sample with no
success satisfies the following upper bound trivially.

Give the empty choice at each site weight one and each triple
weight 6/(Ct²). The normalizer is at most 1+t/C. Define

    b ≤ log(6Q/((2k+W)C)),     G(t) = b−2 log t,     P = log(2Q/W),
    J = a(2P + log k) + n/(C ln 2),
    V = 340 + 192 + 2 log(aT) − 4P.

As before the root ordering count, with X-degree below 2k and
parameter degree two, gives simultaneously

    G(t) Sₜ ≤ V + tJ.

Indeed the subspace choices cost at most ta log k and the
normalization costs at most nt/(C ln 2). The library choice
costs 192 bits once per trial.

**One integral and one tangent.** Choose the directed lower bound
b in the checker. Then G(T) > 4/ln 2, so 1/(tG(t)) is decreasing
and 1/G(t) is concave on [2,T] by differentiation. Write A+Dt
for the tangent to the latter at 16, where

    D = 2/(16 ln 2 · G(16)²),     A = 1/G(16) − 16D > 0.

Split tJ as (t−1)J + J. Integrating the decreasing term and
telescoping the constant part of the tangent gives

    Σ Sₜ/(t(t−1)) ≤ J (ln 2)/2 · ln(G(2)/G(T))
                     + (V+J)(A/2 + D ln T).

The last step uses Σ_{t=3}^T 1/(t−1) ≤ ln T. The checker verifies
that this upper bound is below (m−1)/2 − n/T by more than one
mark on every layer. The extra 151,546 trials cost less than 2⁻³²²
in total. This uses the library list bound in §4 and neither of
the successful sampling events in §§2–4.

The remaining issue is the existence of U. Taking f itself as a
column always satisfies the evaluation condition, but its entries
need not belong to the allowed row spaces.

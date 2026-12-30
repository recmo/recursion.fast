# Changing the rational coordinate after the draws

Use the [13/10/8 domains and agreements](RadiusHarmonic.md) over an
algebraically closed extension E. Choose a nonconstant rational function
φ = A/B in lowest terms, of degree q = max(deg A, deg B). Take the rank
of the label differences over E(φ) inside the space of rational tuples.
The following bounds hold simultaneously, including choices of φ after
the draws, except with probability below 2⁻³⁰⁴.

| Layer | Rank at most r | Degree q | Label bound |
|---|---:|---:|---:|
| L0 | 1 | 9–2,759 | 33,155 |
| L0 | 2 | 56–2,759 | 1,099,254,025 |
| L1 | 1 | 11–194 | 161,419 |
| L1 | 2 | 90–194 | 26,056,093,561 |

There is no frequency hypothesis. Larger q give small affine rank
directly. Section 3 gives the resulting bounds for arbitrary subfields
and a consequence for the same samples as the [rank test](RadiusPivot.md).
Section 4 extends the rank-one bounds down to degrees 4 and 5
respectively at larger list caps.

## 1. Polynomial coordinates

For any D ≥ 0, the following polynomials form a basis through degree
q(D+1)−1 over E,

    Xᵃ Aⁱ B^(D−i),      0 ≤ a < q,    0 ≤ i ≤ D.

Indeed [E(X) : E(φ)] = q. For an indeterminate Z, the polynomial
A(Y)−Z B(Y) is irreducible in E[Y,Z] by linearity in Z and coprimality.
It has positive Y-degree, so Gauss's lemma gives irreducibility over
E(Z). Substitute the transcendental φ for Z. Now divide a putative
basis relation by Bᴰ and use independence of 1,…,X^(q−1) over E(φ).
Counting degrees and vectors proves the assertion even for inseparable φ.

Let a count sites in the marked union at which every label has the
table value. With two or more labels a ≤ k−1. Subtract one label and
divide differences by the product of those root factors. Rank over
E(φ) is preserved. Put D = ⌊(k−1−a)/q⌋. Expand every lane in the
basis above and collect the coefficients of each X power as a polynomial
of degree at most D in Z, to be evaluated at φ and multiplied by Bᴰ.
The resulting vectors over E(Z) have affine rank equal to the original
rank over E(φ), by the same independence. Project to r coordinates
preserving this rank when it equals r. Denote the projected polynomial
vectors by gᵢ. Thus the original labels are a common rational affine
function of

    uᵢ = Bᴰ gᵢ(φ).

Every uᵢ is polynomial, including at the poles of φ. Also the labels'
affine rank over E is at most r(D+1), by expanding these r coordinates
in the D+1 powers above.

## 2. A determinant bound with shared parameters

Put L = ⌈50n/(m−k)⌉. Prove the table by induction with bound Lʳ and
one label at rank zero. Suppose N > Lʳ labels qualify. Rank must
equal r by induction. Any proper affine subspace of the projected
points over E(X) contains at most L^(r−1) labels. Indeed the rank of
the corresponding differences is the same over E(φ) after division
by Bᴰ, by invariance of matrix rank under field extension.

Keep w = m−k+1+qD ≤ m−a active marks per label outside the common
sites. At any such site hit by b = r+1 affinely independent points,
the determinant of their r differences is nonzero as a polynomial
and vanishes at the site. Otherwise the barycentric coordinates of
every uᵢ relative to these points are regular there. Those same
coordinates express the original labels, contradicting activity.

Let Sₜ be the mean number of sites with such an independent group
in a uniform t-subset. By [truncated binomial deletion](RadiusSpan.md#3-finding-enough-independent-groups),

    Σ_{t=r+1}^T Sₜ/(t(t−1)) ≥ (w−n/L)/r − n/T.

Indeed until the hit rows span, each new slot has probability at
least (y−1/L)₊ of enlarging their span at a site of frequency y.
All previous hits lie in the current span.

Take binary logs, C = ⌈12n/m⌉, T = ⌈20rn/m⌉ and W = ⌊k/2⌋. Put

    G(t) = log(b! Q/((rk+W) C)) − r log t,     P = log(2r Q/W),
    J = r(D+1)P + n/(C ln 2),
    K = 340 + 2(q+1)(P + log((k−1)/q₀)) + n/(C ln 2),

where q₀ is the lower degree endpoint in the row. The count gives

    G(t) Sₜ ≤ K + (t−1)J.

To see this, anchor the first sampled vector at zero. Each determinant
has X-degree at most rqD < rk. Its degree is at most r in the
r(D+1)(t−1) individual coefficients and at most rD in the 2(q+1)
shared coefficients of A,B. Use the [two-group root count](RadiusOrder.md#counting-the-shared-and-individual-parameters)
with degree bounds r and r(k−1)/q₀, rounding the latter down before
applying the lemma. These give the displayed prices. Each site has
empty weight one and weight b!/(Ctʳ) per b-subset, so its normalizer
is at most 1+t/C. The first unit of t in this charge is in K.
As in RadiusSpan §4, average the log inequality on the event from
Markov at 2³⁴⁰ for this layer, rank, q, D and t.

**Summation.** Since G(T) > 2r/ln 2, the function 1/(tG(t)) decreases
and 1/G(t) is concave. The first sum is bounded by integration.
For the second use weights r/(t(t−1)) on r < t ≤ T, putting the
remaining r/T at r. Their mean is at most H = r(1+ln(T/r)), because
Σ_{i=r}^{T−1} 1/i + r/T ≤ 1 + ln(T/r). Indeed,
1/i − ln(1+1/i) ≤ 1/i − 1/(i+1) and 1/r+(r−1)/T ≤ 1.
Jensen now gives the contradiction

    (w−n/L)/r − n/T
      > J (ln 2)/r · ln(G(r)/G(T)) + K/(r G(H)).

The [rational checker](radius_field.py) needs only four comparisons
per row. At fixed q the gap is affine in D. At D = 0 it is affine
in q, and at D = (k−1)/q it is concave in q since the only nonlinear
term is a negative multiple of 1/q. Check both q endpoints. The
60,360,015,694 trials cost less than 2⁻³⁰⁴ altogether.

## 3. The field generated by a small sample

For scalar labels pick two distinct members f₁,f₂. Form the field
generated over E by all ratios (fᵢ−f₁)/(f₂−f₁). It is independent of
the pair by subtraction and division. The index below means its
extension degree up to E(X), infinite for the constant field.

| Layer | Index at least d | Maximum list M | Subset size s | Strict increases at most h |
|---|---:|---:|---:|---:|
| L0 | 9 | 487,404,219 | 18 | 12 |
| L1 | 11 | 312,814,457 | 14 | 8 |
| L2 | 17 | 335,384,280,000 | 9 | 3 |

The list bounds use the additional event of [RadiusOrder §2](RadiusOrder.md#2-turning-common-roots-into-a-smaller-coefficient-space).
For the constant field the labels are on an affine line. Otherwise
the generated field has the form E(φ), as proved below, and the
differences have rank one over it. Apply the first table where
available. Above its degree range, §1 bounds the affine rank by
9 on L0 and 8 on L1. On L2 at degree at least 17 the affine rank
is at most 6. The corresponding affine list bounds give M. Likewise
rank two above the first table's ranges implies affine rank at most
18 and 16 respectively, within the protocol caps.

On L2 the list bound alone reaches smaller indices. By §1 an index
at least d forces affine rank at most ⌈101/d⌉. For d = 12, 9 and 7
this gives rank at most 9, 12 and 15, hence list caps of 2⁷⁶, 2¹¹⁶
and 2¹⁵⁶ respectively. The subset estimate below uses the stronger
size bound at index 17.

**Proof of the field assertion.** Let E ⊊ K ⊆ E(X). A nonconstant
element gives finite index by §1. Clear denominators in the monic
minimal polynomial of X over K to obtain F(X,Y), primitive in Y
over E[X], of Y-degree d′ = [E(X) : K]. For any A(X)/B(X) in K
in lowest terms, F divides A(Y)B(X)−A(X)B(Y) by minimality and
Gauss's lemma. Hence F(Y,X) divides this same expression. No
nonconstant polynomial in Y alone divides F(X,Y), since it would
give a constant root of the minimal polynomial over the algebraically
closed constant field. In particular F(Y,X) is primitive in Y.

Modulo F(Y,X) over E(X), every coefficient of the monic polynomial
has the same value at Y and X by the preceding divisibility.
Denominators in Y are units here since F(X,Y) has no factor in X
alone. Substituting these identities and using F(Y,Y) = 0 shows
F(Y,X) divides F(X,Y) over E(X). Thus deg_X F ≤ d′. At least one
monic coefficient φ is nonconstant since X is transcendental.
It has degree at most d′. Now §1 and the tower law force K = E(φ).

**Sampling consequence.** In the whole-domain scalar coverage rows
of [RadiusRelations §2](RadiusRelations.md#2-selecting-labels-with-no-short-relations),
one may additionally require that **every s-subset of the chosen
labels generates a field of index below d**. For tuples this refers
to the fixed separating scalar projection used to sample.

Indeed fix s slots of the full iid ordering, require distinct labels
and reveal them in order. From the third onward track the growing
field of ratios. The first strict increase from E leaves index at
most k−1 by §1. Each further strict increase at least halves the
index. Thus if the final index is at least d there are at most
h = 1+⌊log((k−1)/d)⌋ strict increases. At each other step the
conditional probability of staying in the field while its index
is at least d is at most M/N. The whole set of labels that could
keep it unchanged has generated field inside that field.

With t₁ the maximum sample size and N above the protocol cap, the
failure probability is at most

    binom(t₁,s) 2^(s−2) (M/N)^(s−2−h) < .0001.

This leaves more than 1/4096 good orderings after the three other losses
of .0001 in RadiusRelations. The estimate concerns the sampled
polynomials. Other realizations of the mask may have larger index. It permits
arbitrary lists generating E(X) itself, so the unrestricted
agreement targets remain open.

## 4. Smaller indices by interpolation

With the [prefix bound](RadiusWidth.md) we can include arbitrary
rational coordinates of lower degree. This gives the following
additional rank-one bounds and simultaneous subset conclusions.

| Layer | Index at least d | Maximum list | Subset size | Strict increases at most |
|---|---:|---:|---:|---:|
| L0 | 4 | 2⁶⁷ | 54 | 13 |
| L1 | 5 | 2⁵⁷ | 24 | 9 |

The index statement is for scalar labels as in §3. The list bound
also applies to tuples whose differences have rank at most one over
E(φ) for any φ of degree at least d. For degrees above ten this
follows from §§1–3. The additional exception probability below is
less than 2⁻³⁰⁰, to be added to the earlier bounds.

### Repeated images

Uniformly over nonconstant φ of degree at most ten, at most 110
indices need be discarded to make the images of the draws distinct
in the projective line. In fact, 110 excess indices would give a
set of 110 indices each with an equal-image partner outside the set,
by keeping one representative per image. Partners may repeat.
Fix these choices and condition on all draws outside the set.
At a partner location y the equation on the fresh location X is

    A(X)B(y) − A(y)B(X) = 0.

Its specialization is nonzero since A and B are coprime and φ is
nonconstant. The X-degree is below eleven, with parameter degree two
in 22 coefficients. The [root ordering lemma](RadiusOrder.md#1-an-elementary-count-for-nonlinear-parameters)
with W = 11 gives total probability at most

    binom(n,110) n¹¹⁰ (22/Q)¹¹⁰ (2Q/11)²² < 2⁻³³⁰.

Here a new coordinate can be chosen after all draws. Replacing φ by
a fractional linear transform preserves its field, degree and fibers.
Choose its pole away from the finite image of the draws so B is
nonzero on them.

### Interpolation in the changed coordinate

Assume d ≤ q ≤ 10. Use §1 with r = 1. At every active site the
projected polynomials gᵢ of the marking labels agree at φ(x), by
the determinant argument and B(x) ≠ 0. They are distinct. Discard
the repeated images and write j = D+1. The remaining labels each
have at least

    w = m−k+1+d(j−1)−110

marks, since q(j−1) ≤ k−1−a. Use [RadiusWidth §§2–5](RadiusWidth.md#2-choose-a-prefix-by-maximizing-a-ratio)
with degree range 1 ≤ j ≤ h = ⌈k/d⌉, w₀ = m−k+1−110, g = 5/4
and the following constants.

| Layer | u | C | T | z₀ | Gap at 1 | Gap at h |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 29/5 | 2,400 | 5,300 | 5 | 6,195 | 99 |
| L1 | 7/2 | 18,000 | 29,500 | 7 | 443 | 54 |

The prefix argument uses the indices with their original draws.
Only the pair test changes. Once a prefix and j inside marks per
slot are specified, condition on the **original** prefix locations.
Keep A,B as shared polynomial parameters. Interpolate each gᵢ
using its j chosen values in the changed coordinate, subtracting
the first polynomial so its j chosen values are zero. With
D = j−1, the interpolation matrix has entries

    A(x)ˡ B(x)^(D−l),      0 ≤ l ≤ D,

and right side the corresponding table value times B(x)ᴰ. It is
invertible at the witness since these images are distinct and finite.
By Cramer's rule, each slot denominator and numerator has degree
at most jD in the shared parameters. Numerators are also linear in
the free table entries. For an outside pair clear both determinants
and multiply by B(X)ᴰ. The resulting comparison has X-degree at
most qD < k and shared degree at most 2jD+D ≤ 4k². It is nonzero
at the witness as a polynomial of X by transcendence of φ.

Use the [two-group root count](RadiusOrder.md#counting-the-shared-and-individual-parameters)
with W = ⌊k/4⌋. Thus in RadiusWidth §3 use

    p = log(2Q/W),       G₀ ≤ log(2Q/((k+W)C)),

and add 22 log(8Qk²/W) to K. In §5 this adds the same amount
inside the maximum defining E. The free table entries are still
counted by the actual union of interpolation sets. Give each
specified outside pair weight 2/(Ct) before normalization. As in §2,
Markov costs 2⁻³³⁰ per trial. For each t run one trial per q and j
with q(j−1) < k, using coefficients through degree q and charging the
full 22 parameters. Counting (11−d)h(T−1) per layer plus the two
collision events gives at most 285,569,660 trials, below 2²⁹.

The rest of the prefix proof is unchanged. For the quadratic
c₀+c₁z−c₂z² use c₀+max(c₁,0)²/(4c₂) since z ≥ 0. The gaps in
the table are in marks rounded down. The [checker](radius_width.py)
verifies both endpoints, the collision estimate and the sampling
bound of §3 with the new list caps. One more loss below .0001
still leaves probability above 1/4096. Thus every indicated subset
on the selected sample generates a field of index below d, including
when the entire list generates E(X). A proof excluding such lists
would still need to handle these low indices.

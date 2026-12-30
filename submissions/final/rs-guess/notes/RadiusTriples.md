# Two constraints from an outside triple

This extends [RadiusReference](RadiusReference.md) to the entire L1
reference set and improves the L0 threshold. It also gives an exact
dimension calculation for four labels. Its new ingredient is rational
interpolation in the locations of roots distinguishing one label from
the other two.

## Bounds

Use independent uniform draws from a set of q=2⁶⁴ field elements.
Take a table and a reference polynomial tuple of degree below k that
agrees with it at all m sites of P. Consider other distinct tuples of
degree below k with m chosen marks each on the same table. Require
distinct evaluation points on P and the marked support. All choices
can follow the draws.

Except on an event of probability below 2⁻²⁶⁸ in total, the number
of other labels with at least h marks in P is strictly below the
last column, simultaneously for all choices.

| Layer | n | k | m | h | Upper bound |
|---|---:|---:|---:|---:|---:|
| L0 | 14,155,776 | 21,734 | 48,902 | 21,404 | 330 · 2⁴⁰ |
| L1 | 4,980,736 | 1,362 | 3,065 | 1,359 | 3 · 2⁴⁰ |

Use each member of a list as the reference in turn. Greedily keeping
one label and deleting it and all its neighbors removes at most the
tabulated bound at a time. Thus more than 2⁷⁷ labels imply a sublist
of more than 2²⁸ on L0 with pair overlaps at most 21,403, or more
than 2³⁵ on L1 with pair overlaps at most 1,358. Compared with
RadiusReference the new L0 extraction trades size of this auxiliary
sublist for less overlap. The original L0 result at 21,534 remains
available. Neither extraction changes the protocol list cap.

## Interpolation lemma

Work over an algebraically closed field. Subtract the reference and
denote three nonzero, pairwise distinct scalar differences by f₁,f₂,f₃.
For tuples choose a common projection preserving all distinctions
and all nonzero differences from the reference at P. Let R_i be
the **exact** set of zeros of f_i in P. Write a_i=|R_i| and

    f_i(Z) = u_i(Z) product_{j in R_i} (Z−x_j),   deg u_i < k−a_i.

Ignore the roots common to all three by dividing out their shared
polynomial. Partition the remaining active sites of P into six sets.
A_i contains sites present only in R_i. B_i contains sites present
in both other sets and missing from R_i. Use the same letters for
their monic root polynomials and write α_i and b_i for the degrees.
If g is the common root count, the reduced differences have form

    F₁ = u₁ A₁ B₂ B₃,   F₂ = u₂ A₂ B₁ B₃,   F₃ = u₃ A₃ B₁ B₂.

On s outside sites impose one comparison at each, with T of the
sites requiring equality of all three. No outside site is an active
root. Let L be the number of active sites and K=sum_i (k−a_i).
The transcendence degree of the L active locations, the coefficients
of the u_i and the s outside locations together is at most

    L + K − T.                                                   (1)

This holds also for the reduced equations alone on the open set where
the locations are distinct, the F_i are nonzero and distinct and
F_i is nonzero at each root of B_i.

Relabel so b₃ is largest. First reveal all active roots except those of
A₃ and B₃, and the coefficients of u₁,u₂. The T triple locations
are algebraic over the revealed data, being roots of the nonzero
polynomial u₁ A₁ B₂ − u₂ A₂ B₁. Its degree gives

    T ≤ k−1−g−b₃ ≤ α₃ + (k−a₃) + b₃ − 1,

using a₃=g+α₃+b₁+b₂ and b₁+b₂ ≤ 2b₃. At each triple location x
we know the ratio

    V(x)/B₃(x) = u₁(x) A₁(x)/B₁(x),   V = u₃ A₃.

Put d=α₃+k−a₃ and b=b₃. The unknown V has degree below d and B₃
is monic of degree b. These d+b coefficients satisfy T independent
linear equations. To check independence use the actual solution,
where V and B₃ are coprime by exactness of the zero sets. The map

    (v,c) ↦ v B₃ − V c,     deg v < d,   deg c < b

is an isomorphism onto the polynomials of degree below d+b. Indeed
its kernel requires B₃ to divide c, forcing c=0 and then v=0.
Evaluation at T distinct sites is surjective, and division by B₃(x)
at each site gives exactly the linear parts of the ratio equations.

The roots of A₃ and B₃ are algebraic over the recovered coefficients
since V is nonzero. Division recovers u₃. All remaining outside
locations are algebraic by their pair comparisons. This proves (1).

## Consequence for general four-label patterns

Take four distinct degree-below-k scalar polynomials with the first
anchored to zero by subtraction. Allow the other 3k coefficients and
all n locations to vary. At each site equate the marked labels, with
locations distinct on the marked support. If the separating locus is
nonempty, each component there has codimension exactly

    sum_j (number of marked labels at j − 1)₊

in this n+3k dimensional space. This statement concerns the joint
space before projection to the locations.

Indeed take P to consist of sites marking the anchor and at least one
other label. At a generic point use the actual zero sets there, which
may contain more than the required zeros. Outside P count only sites
with at least two other labels, giving s sites and T triples. Add
the |P|−L omitted inside locations and n−|P|−s unused locations to
(1). The dimension is at most n+3k−sum_i a_i−s−T, giving at least
the claimed codimension. The opposite inequality follows by cutting
with the displayed number of equations, one comparison for each
marked label after the first at its site. Passing to the separating
open set preserves component dimensions. This calculation does not
assume equal a_i or any frequency conditions.

## Counting the triple descriptions

For the numerical bounds, group the neighbors by their exact number
a of agreements with the reference in P, including unmarked ones.
There are at most k−h classes, h ≤ a ≤ k−1. It suffices to exclude
N=2⁴⁰ labels in any one class. For each label fix w=m−k+1 marks
outside P, which exist by the ordinary pairwise root bound.

Use the priors of RadiusReference with the exact inside sets of size a.
For the new trial take t=3 and send only the active inside masks.
An outside site can be empty, test a specified pair or test all three.
Give these choices weights 1, z/3 per pair and z₃ for the triple.
A description using s sites and T triples has realization probability
at most

    (K+1) q^K (k/q)^(s+T),    K=3(k−a).                        (2)

Unlike the pair-only calculation, the active inside variables remain
in the incidence space. The s+T comparisons in the reduced polynomials
have total degree at most k including these variables, the evaluation
variable and the coefficients. For each rank r of the coefficient
system cut the coefficients by a generic affine slice of dimension r.
As in [RadiusDimension](RadiusDimension.md), one slice suffices over
the finitely many counted grid points of that rank. It meets each
kernel in a single solution on the required nonempty open set.
Each component through a counted point has dimension at most L+K−T
by (1), since the slice parameters are recovered from the coefficients.
The sum of degrees is at most k^(s+T) by successive hypersurface cuts.
Count grid points with isolated slice fibers by the grid bound of
RadiusDimension and divide by q^(L+s). Summing over ranks gives (2).
No union over P or the omitted common roots is needed. Their locations
do not enter these reduced equations.

## Checking all frequencies

Sample labels independently and uniformly with replacement. For
outside frequency y, write H(y)=Pr[Bin(3,y)≥2]. Set

    p₂ = log₂(q z/(3k)),      p₃ = log₂((q/k)² z₃).

Always take the triple when available. Thus the site's expected log
reward before normalization is H(y)p₂+y³(p₃−p₂). The checker rounds
both prices down and verifies p₃ ≥ p₂ > 0 for the rounded prices.
It charges n log₂(1+z+z₃), 64K and log₂(K+1) plus the inside cost.

Mix these trials with the pair-only ones of RadiusReference. The same
bounds work uniformly over a in the indicated range. Use k−1 in the
inside cost since the active probability 1−x^t−(1−x)^t and the subset
count increase up to x=1/2, and (k−1)/m<1/2. For the short prior
actually set its activation probability using k−1, which bounds the
mean number active from above. Use h for the common intersection
credit h²/m and the coefficient charge t(k−h). The formal score
on repeated samples is at most 132n since z+z₃<4. Charge
132n choose(t,2)/N for repeats and 281 bits per trial.

Run `python radius_triples.py` with assertions enabled. The JSON uses
the RadiusReference format. A negative last entry −g indicates
z₃=gtw/(1000n) and the triple trial, with z=ftw/(1000n) as before.
The positive mixture normalized by tw uses the nonnegative multiplier
on w/(ny)−1 as in RadiusReference. The two verified margins in
millionths are 73,612 and 52,115. A violating class would force a
distinct sample above 280 bits. The union over 330·10+3·13 trials
costs less than 2⁻²⁶⁸. The proof does not cover L2 or exclude large
lists whose pairwise overlaps already lie below the new thresholds.

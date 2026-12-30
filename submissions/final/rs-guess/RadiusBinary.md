# List bounds over finite subfields

Use the [13/10/8 domains, tuples and marks](RadiusHarmonic.md).
Measure dimension over the subfield of size q, counting whole
polynomial tuples as vectors. The coefficients themselves can lie
anywhere in the ambient field. Each q below satisfies log₂ q ∣ 64, so the draw field
contains the required subfield.

**Claim.** Except with probability below 2⁻³⁰² across all rows,
every affine space of dimension at most R meets the indicated list
cap against any one table. Space, table and marks can follow the draws.
For the [extra BEEP samples on L0 and L2](RadiusBEEP.md) use 45,000,
3,180 and 230 marks and list caps 2¹¹², 2⁸³ and 2¹¹⁶ respectively.
Entries are (R, H, 1000x), with H and x used only in the proof.

| q | L0 | L1 | L2 |
|---:|---:|---:|---:|
| 2 | 152, 23, 615 | 116, 25, 631 | 172, 32, 645 |
| 4 | 91, 14, 449 | 70, 17, 478 | 106, 21, 500 |
| 16 | 63, 11, 320 | 49, 11, 351 | 72, 12, 361 |
| 256 | 47, 6, 210 | 33, 6, 211 | 41, 6, 173 |
| 65536 | 30, 3, 90 | 18, 3, 61 | 22, 3, 35 |

The original binary bounds at caps 2⁷⁷, 2⁷⁷, 2⁷⁶ use
(100, 22, 612), (103, 26, 630), (101, 26, 630).
For example, restriction of scalars alone gives L0 dimension 19
over the field of size 256 from the new binary row. Testing over
that field directly gives 47. The [ordinary affine rank bound](RadiusOrder.md)
uses the entire coefficient field. Lists of high rank over every
field remain open.

## Selecting a sublist

Suppose a finite list violates a row with cap M. Among its nonempty
sublists choose one maximizing N xᵈ, where N is its size and d its
affine dimension. Since the original dimension is at most R,

    N xᵈ > L = M xᴿ ≥ 1.

In particular d ≥ 1. Let V be the difference space of the sublist.
At a marked site j let aⱼ be the rank of evaluation on V. All labels
marking j lie in one affine fiber of dimension d−aⱼ. By maximality
their fraction yⱼ is at most x^aⱼ. If aⱼ = d the fiber contains at
most one label, giving the stronger yⱼ ≤ 1/N. Pad unused sites with
aⱼ = d and yⱼ = 0. Then

    m = Σⱼ yⱼ ≤ Σⱼ x^aⱼ − |{j : aⱼ = d}| (xᵈ − 1/N).         (1)

## Counting sites where a combination vanishes

For h linearly independent polynomial tuples of degree below k, let
s count sites with distinct draw values where evaluation makes them
dependent over the subfield. A relation up to scaling has
Tₕ = (qʰ−1)/(q−1) choices by normalizing its first nonzero entry.
For h = 1 take B₁ = k−1 by root counting. For 2 ≤ h ≤ H use
binary logs and set

    W = ⌊k/4⌋,    P = log(Q/W),    Q = 2⁶⁴,
    Gₕ = log(Q h k / (2.72 n (k+W)Tₕ)),
    Bₕ = ⌊(310 + P h k)/Gₕ⌋.

We have 0 < Gₕ < P. Except with probability below 2⁻³¹⁰ for this h,
every such collection has s ≤ Bₕ. Indeed, otherwise choose exactly
b = Bₕ+1 > h k sites and specify a direction at each. A
linear projection of tuples over an infinite extension preserves
all the finitely many nonzero combinations as nonzero polynomials.
Now apply [the root count](RadiusOrder.md#1-an-elementary-count-for-nonlinear-parameters)
with hk scalar coefficients and parameter degree one. The probability
for this pattern is at most ((k+W)/Q)ᵇ (Q/W)^(hk).
Summing over at most (2.72 n/b)ᵇ Tₕᵇ patterns gives a log bound
of at most P h k − b Gₕ < −310. There are 179 distinct tests in total.

## A finite identity for the rank weights

Let I(a,h) be the probability that h independent uniform draws from
a vector space of dimension a are linearly independent. Then

    I(a,h) = ∏_{i=0}^{h−1} (1−q^(i−a)),

with value zero when h > a. Draw h vectors independently from V.
Their evaluations at j are uniform independent draws in dimension
aⱼ. When the original vectors are independent, their evaluations
can be dependent at at most Bₕ marked sites by the simultaneous
count above. Otherwise use n. Consequently

    Σⱼ (1−I(aⱼ,h)) ≤ n − (n−Bₕ) I(r,h).                       (2)

For r = min(d,H) and h ≤ r we used I(d,h) ≥ I(r,h) and Bₕ ≤ n.
This averaging is over a fixed
realized domain and has no probability charge.

To combine these tests put u = 1/q, P₀(X) = 1 and
Pₕ(X) = ∏_{i=0}^{h−1} (X−uⁱ). For every integer a ≥ 0,

    Xᵃ = Σ_{h=0}^a C(a,h) Pₕ(X),    C(a,h) = I(a,h)/I(h,h).

Indeed X Pₕ = Pₕ₊₁ + uʰ Pₕ. The coefficient recurrence follows
by factoring C(a+1,h) out of C(a,h−1) + uʰ C(a,h). The remaining
factor is

    ((1−uʰ) + uʰ(1−u^(a+1−h))) / (1−u^(a+1)) = 1.

Use zero for coefficients outside the row. This proves the identity
by induction from a = 0. Since 1/q < x < 1 only the first factor
of each nonempty product Pₕ(x) is negative. Thus with positive
weights wₕ = −Pₕ(x)/I(h,h) for h ≥ 1 we have

    xᵃ ≤ 1 − Σ_{h=1}^r wₕ I(a,h),                              (3)

with equality through a = r. Summing (3) and applying (2) with equality in (3) at r gives

    Σⱼ x^aⱼ ≤ n xʳ + Sᵣ,    Sᵣ = Σ_{h=1}^r wₕ I(r,h) Bₕ.

For d ≥ H the checker verifies n xᴴ + S_H < m. For d < H
we have (qx)ᵈ ≥ N xᵈ > L. Apply the root count to a basis of V.
At least n−B_d sites have rank d, including the padded sites.
Using 1/N < xᵈ/L in (1) gives

    m < S_d + xᵈ (B_d + (n−B_d)/L).

The checker verifies that this right side is below m for every
remaining d. This is where injective evaluation saves the cost of
allowing all qᵈ labels in low dimensions.

Run [radius_binary.py](radius_binary.py) for the rational inequalities.
Rounding P up and Gₕ down only enlarges Bₕ. For formalization the
only dimension checks are d = 1 through H, with H covering the whole
tail. The same root events work for both choices of cap.

## Distinct differences in arbitrary lists

There is a separate deterministic test with **no dimension bound**.
It uses only the distinctness of the marked evaluation points.
For N labels write Aᵢ for their m-element mark sets. For each nonzero
difference g of two labels put

    Z_g = ⋃_{fᵢ−fⱼ=g} (Aᵢ ∩ Aⱼ),      z_g = |Z_g|.

Every point in this union is a root of the same nonzero polynomial
tuple, so z_g ≤ k−1. Use the union across representations, since
different pairs giving g can share different marks. For any t ≥ 1,

    N binom(m,t) − binom(n,t) ≤ Σ_g binom(z_g,t).             (4)

In fact the summand can be replaced by the number of distinct
t-subsets contained in some single intersection giving g.

To see this, group mark observations by their t-subset S of sites.
If c labels mark all of S, choose one of them as reference. The other
c−1 give distinct nonzero differences from that reference, each
realized on S. Thus at most one observation per S goes uncharged,
and no pair (g,S) is charged twice. This proves (4).

Let Dₜ count differences represented by a pair sharing at least t
marks. The strengthened form of (4) and z_g ≤ k−1 give, for t < k,

    Dₜ / N ≥ (binom(m,t) − binom(n,t)/N) / binom(k−1,t).

The right side increases with N. Substitution of the original cap gives
the following strict bounds by integer arithmetic.

| Layer | t | Dₜ / N exceeds |
|---|---:|---:|
| L0 | 9 | 185 |
| L1 | 7 | 117 |
| L2 | 5 | 68 |

With the larger BEEP caps the corresponding (t, strict lower bound)
pairs are (13, 2208), (7, 150) and (8, 919).

This rules out small difference sets even for lists spanning many
binary dimensions. A general list can have nearly N²/2 distinct
nonzero differences, so (4) alone does not give the desired cap.

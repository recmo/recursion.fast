# List bounds for concentrated marks

Consider the [13/10/8 draw proposal](notes/RadiusExceptional.md).
It would average about 32,556 bytes if the three unrestricted list
bounds held. Here is a restriction on all three layers at those
agreement targets. Its proof uses a single inequality per row.

| Layer | Sites n | Dimension k | Marks m | List cap |
|---|---:|---:|---:|---:|
| L0 | 13,369,344 | 24,838 | 45,000 | 2⁷⁷ |
| L1 | 5,242,880 | 1,556 | 3,180 | 2⁷⁷ |
| L2 | 2,621,440 | 101 | 230 | 2⁷⁶ |

Draw the sites independently and uniformly in a field of size
Q = 2⁶⁴. Use distinct polynomial tuples of degree below k over any
extension, each marking m agreements with a common table. Require
distinct evaluation points on the union of the marks. All choices,
including the sets below, may follow the draws.

**Claim.** Except with probability below 2⁻²⁹⁰ in total, every
B-site set contains at least h marks of at most M labels. In any list
above the cap, every R-site set contains at most h−1/2 marks per
label on average.

| Layer | B | h | M | R |
|---|---:|---:|---:|---:|
| L0 | 32,700 | 24,838 | 109,523,727 | 32,717 |
| L0 | 24,838 | 23,960 | 11,732,892 | 24,846 |
| L1 | 2,160 | 1,556 | 41,019,605 | 2,182 |
| L1 | 1,556 | 1,500 | 3,735,780 | 1,565 |
| L2 | 143 | 101 | 18,350,121 | 172 |
| L2 | 101 | 98 | 1,668,208 | 115 |
| L0 | 90,000 | 45,000 | 127 | 90,060 |
| L1 | 7,400 | 3,180 | 127 | 7,470 |
| L2 | 600 | 230 | 127 | 700 |

Sections 1–4 prove the first six rows. Section 5 uses just six
sampled labels to handle h = m. For comparison, counting pair
intersections alone forces a union of size at least
Nm²/(m+(N−1)(k−1)) for N labels by Cauchy–Schwarz. The last three
rows improve on that bound at N = 128.

These bounds allow arbitrary marks outside the chosen set. A
[separate mean intersection bound](RadiusOverlap.md) also restricts
families with no small common region. The unrestricted case remains open.

## 1. Count pairs by deleting one label

In a fixed family of T labels with w marks each, let Uₜ and Sₜ
be the mean numbers of sites hit at least once and at least twice
in a uniform t-subset. Then

    Sₜ = t Uₜ₋₁ − (t−1) Uₜ,
    Σ_{t=L+1}^T Sₜ / (t(t−1)) = U_L/L − U_T/T.                 (1)

Indeed deleting a uniformly chosen member leaves a uniform
(t−1)-subset. Exactly the singly hit sites can disappear, each with
probability 1/t. The second equality follows by cancellation. It
holds for arbitrary incidence sets and uses no independence of sites.
In particular, one can sum a whole family of pair bounds without
optimizing a distribution on site frequencies.

## 2. Combine the overlap and occupancy bounds

Set w = m−h, d = ⌈3n/w⌉, T = 7d, W = ⌊k/4⌋ and L = 32.
Suppose more than M = (B−h+1)(T−1) labels have at least h marks in
a B-site region. Order the region by index. Group labels by the
position of their h-th mark. Some T labels have exactly h marks in
the same prefix P, of size j between h and B. Use (1) on the w
marks per label outside P.

Write y for a site's mark frequency among those T labels. We combine
three quantities. The first charges frequent sites, the second tests
pairs outside P, and the third counts the outside union. Put

    f(y) = y² + .28 y²(1−y),
    E = k + (310 + 5120m/T + log k + 5000k/(3·693))/256.

All logs without an indicated base are binary. We claim

    h (x + .28 x(1−x)) + .84 w ≤ E + (S₁₄ + 91w/T)/8 + (7/8) U₃₂/32,     (2)
    x = h/B.

First, the [five-label calculation](RadiusOverlap.md)
through its averaging step gives Σ f(y) ≤ E. Only §1 of that note
is used. Take V = k/3 in its prior, F = log(Q/k) and A₀ = log(15n/k).
The repetition cost is at most 512m · 10/T bits for a list of size T.
The calculation requires
A₀ + F/3 < 64 and gives the coefficient on y²(1−y) before dividing
by 256 as

    F(6−7y+4y²) − A₀(10−10y+5y²) ≥ 256 · .28.

The checker completes the square. This costs one trial per row.
On P, pad the frequencies with zeros to B entries. Since f is convex
on [0,1] and their sum is h, they contribute at least B f(x).

On each outside site put q = 1−y. Use the fixed polynomial inequality

    f(y) + (1−q¹⁴−14yq¹³)/8 + 7(1−q³²)/256 ≥ .84 y.

For y > 0 divide by y. The three terms become y + .28yq,
(Σ_{i=0}^{12} qⁱ − 13q¹³)/8 and 7 Σ_{i=0}^{31} qⁱ/256.
Subtract .84 and apply the [coefficient test](radius_arithmetic.py)
on the intervals with endpoints 0, 1/2, 5/8, 3/4, 1. Substituting
q = (l+ru)/(1+u) on [l,r] and multiplying by (1+u)³¹ gives only
nonnegative coefficients. For y = 0 the original inequality is exact.

The two added probabilities count two or more hits in 14 iid draws
and one or more in 32 iid draws, with their indicated multipliers.
For the union, discarding repeats and completing to a distinct sample
can only increase the count. For the pair probability this coupling
alone would lose sites hit twice by the same label. We account for
that loss by charging at most w sites per discarded draw. There
are at most binom(14,2)/T = 91/T discarded draws in expectation by
counting equal pairs. The completed sample is uniform by symmetry.
Summing over outside sites gives (2).

## 3. Charge one rank increment at each outside pair

Use binary logs. Fix t between L+1 and T. Specify P and the h
inside marks per selected label. The number of descriptions is at
most (B−h+1) binom(n,B) binom(B,h)ᵗ since B < n/2. Condition on
the locations of P. Discard infeasible interpolation sets.
Subtract the first polynomial from all polynomials and the table.
Its h inside values are now zero. Choose the remaining j−h table
values and k−h free coefficients per other polynomial, using
interpolation plus a multiple of the product of its h root factors.
This gives a linear parametrization with at most

    K = B−k + t(k−h)

scalar parameters. The equations are over the base field. A tuple
solution over an extension distinguishes each pair in some coordinate,
so the corresponding base-field solution space also distinguishes it
by row reduction.

At each outside site choose either no pair, of weight one, or one
specified pair of labels, of weight 1/d². Normalize by
Zₜ = 1+binom(t,2)/d². At a selected site test equality of the pair.
Before exposure discard the path if the pair agrees identically on
the current space. Otherwise choose a distinguishing solution.
A zero rank increment requires a root of its difference, with
probability at most (k−1)/Q. Thus for increment r the conditional
expectation of Q/(k+W) times (W/Q)ʳ, counting only surviving paths,
is at most one. Sum the products with the normalized mask weights
and uniform inside description prior. The expectation is at most one.

A witness yields a surviving path choosing one pair at each multiply
hit outside site. Rank increments sum to at most K. Markov at 2³¹⁰
bounds all witnesses simultaneously, with exception 2⁻³¹⁰ for this t.
Averaging the resulting **log** inequality over distinct samples gives

    G Sₜ ≤ C + t A + n log Zₜ,                                 (3)
    G = log(Q/((k+W)d²)),    p = log(Q/W),
    C = 310 + log(B−h+1) + B log(2.72 n/B) + p(B−k),
    A = log binom(B,h) + p(k−h).

Here binom(n,B) ≤ (en/B)ᴮ and e < 2.72. No adaptive conditioning
on a chosen witness is needed. Each possible prefix is accounted for
in the description prior before averaging.

## 4. Sum the normalization charges algebraically

Let zₜ = ln Zₜ. Summation by parts, z₁ = 0 and ln(1+x) ≤ x give

    Σ_{t=2}^T zₜ/(t(t−1))
      ≤ Σ_{i=1}^{T−1} (zᵢ₊₁−zᵢ)/i
      ≤ Σ_{i=1}^{T−1} 2/(2d²+i(i−1))
      ≤ Σ_{i=1}^{T−1} 3/((i+d−1)(i+d)) ≤ 3/d.

The third inequality after clearing denominators is exactly
(i−2d)(i−2d−1) ≥ 0 for integers i. The final sum telescopes.
Also Σ_{i=L}^{T−1} 1/i ≤ ln((2T−1)/(2L−1)) by integrating 1/x
over the unit intervals centered at i and using convexity.

Divide (3) by t(t−1) and sum. Using U_T ≤ n gives

    U₃₂/32 ≤ n/T + (C/32 + A ln((2T−1)/63) + 3n/(d ln 2))/G.

For t = 14 use the same test with pair weight w/(91n), so the
normalizer is 1+w/n. With G₁₄ = log(Qw/(91n(k+W))) this gives

    S₁₄ ≤ (C + 14A + 1000w/693)/G₁₄.

Substituting these upper bounds into (2) gives a strict contradiction
on each of the first six rows. The [rational checker](radius_harmonic.py)
also verifies
2(R−h+1) M binom(R,h) ≤ cap · binom(B,h). Indeed, a random B-subset
of an R-site set retains any fixed h marks with probability
binom(B,h)/binom(R,h). At most a fraction 1/(2(R−h+1)) of an
oversized list can have h or more marks there, proving the average
claim.

## 5. All marks in a region

For the three rows with h = m take N = 128. Use one reference
label and five other labels. The following inequality applies to
**any** N labels, even if their marks use the entire domain.
Write cⱼ for the number marking site j. Then

    Σⱼ f(cⱼ) ≤ 310 + 5kP + m(log(2.72 n/m) + 5 + 1000/693),    (4)
    P = log(Q/k),     G = log(Qm/(20kn)),
    f(c) = 5P c(c−1)/(N(N−1)) + G b(c).

Here b(c) is the probability that in a uniform ordered sample of
six distinct labels the reference misses the site and at least
two of the others mark it. For c < N put v = N−1−c. Then

    b(c) = (N−c)/N · (1 − (binom(v,5)+c binom(v,4))/binom(N−1,5)),

and b(N) = 0. Take P rounded up and G rounded down as in the
checker. This is safe because the coefficient of P on the left
sums to at most 5(k−1) by the root bound.

### A reference with five intersections

Specify the reference's m marks and, for each of the five other
slots, its intersection with these marks. There are at most
binom(n,m) 2^(5m) descriptions. Condition on the reference sites
and discard repeated points there. Subtract the reference label.
If the five intersections have total size I, the remaining scalar
coefficient space has dimension 5k−I. Indeed each intersection
forces a distinct set of roots for its own slot, and each size is
at most k−1. No sites outside the reference have been exposed.

Apply §3 with W = k. At each outside site give weight one to the
empty choice and m/(10n) to each of the ten pairs, then normalize.
The total log normalization is at most n log(1+m/n) ≤ 1000m/693.
Each site with at least two outside hits supplies one pair.
If there are s such sites, the same rank test and uniform description
prior give

    P I + G s ≤ 310 + 5kP + m(log(2.72 n/m) + 5 + 1000/693).

The failure probability is at most 2⁻³¹⁰ for the layer. The bound
holds simultaneously for all six-label samples. Taking the mean
over the samples gives (4).

### Convexity without an occupancy search

For a fixed count j among the six sampled labels the conditional
probability of the event in b is g(j) = (1−j/6) 1_{j≥2}.
To compute the second forward difference at c, start with c
marked labels and turn on two further labels separately and
together. The alternating sum cancels unless both are sampled,
with probability 30/(N(N−1)). Given this, let J count hits among
the four others, sampled from N−2 labels with c marked. Since
the only nonzero second differences of g are 4/6 at zero and
−5/6 at one,

    N(N−1) Δ²f(c) = 10P + 5G (4 Pr[J=0] − 5 Pr[J=1]).

Writing L = N−2 = 126 gives

    Pr[J=1] ≤ 4c(L−c)³/(L(L−1)(L−2)(L−3)) < 1/2.

For the last inequality use c(L−c)³ ≤ 27L⁴/256 by AM–GM.
Thus f is convex since 5G < 4P. All constants are rational
after the directed log bounds.

If the N labels use only B sites, pad to B with zeros. Their
counts sum to Nm. Write Nm = qB+r with 0 ≤ r < B. Transferring
one hit from a higher count to a lower one when the gap is at
least two cannot increase the sum of f. Hence (4) requires

    (B−r) f(q) + r f(q+1) ≤ 310 + 5kP + m(log(2.72 n/m) + 5 + 1000/693).

The checker verifies a strict contradiction on each of the last three rows.
The same random subset argument as in §4 gives the R columns.
More generally, for a region of B sites containing H marks in total
across the N labels, the identical inequality with qB+r = H is
necessary since f is nonnegative outside the region.

## Reproduction

Run `python radius_harmonic.py` with assertions enabled. The union
bound charges 1,004,246 trials across the nine rows, fewer than 2²⁰.
The checker evaluates nine margins and a fixed polynomial of degree
31. For Lean, (1) and the second difference in §5 can both be proved
by counting nested finite subsets. The normalization in §4 reduces
to a finite sum and an integer polynomial inequality. Both arguments
reuse the fresh rank test of [§1](Radius.md).

# Identifying nonuniformly sampled labels after trimming

Use the L2 model of [RadiusTop](RadiusTop.md), with n = 2,490,368
independent uniform draws from a set of 2⁶⁴ distinct field elements
and k = 101. Set m = 500. Allow polynomial tuples over extensions
and require distinct evaluation points on the union of the marks.
The common table, labels and m marked matches per label may all be
chosen after seeing the draws.

Outside probability **99 · 2⁻²⁸⁰**, any list above 2⁷⁶ contains
**65,536 labels with mean pairwise intersection above .360 marks**
over distinct pairs. For comparison the independent uniform site
benchmark m²/n is .10039. The restriction below also excludes
concentration at the other extreme.

This is conditional progress at marked radius 99.97992%. The
unconditional L2 result still requires 530 agreements. The separate
20-position allowance is unchanged.

## The remaining frequency range

Take any M = 2⁷⁶+1 members of the list. For a law w on them write
y for the site marking probabilities and E for the site average with
masses y/m on positive sites. Set p = m/n and a = k/m. Use base-two
logs and maximize

    E log y + H(w)/6

over the whole simplex. For **every** maximizer the finite check proves

    2.4 < h = E log(a/y) < 8.1.

Indeed, the endpoint argument of [RadiusMoments](RadiusMoments.md)
gives each atom weight below 1/N for N = 65,536. The comparisons are

    a + 1/N < .204,    2⁷⁶ p⁶ > max(1, N · .204⁶).

In particular E y ≤ (k−1)/m + 1/N < a. For the split use
z = y exp(3(.204−y)). On E z ≤ .08, [RadiusTilt](RadiusTilt.md)
bounds the collision probability by 2⁻⁷⁶ (.08/p)⁶ < 2⁻²⁴.
Otherwise use 1/N. The contraction power here is exactly six.

By comparison with the uniform law on M members, the divergence
of its site law from uniform sites is at most E log(y/p) for the
maximizer. Thus it is below log(a/p)−2.4 < 7.575 bits.
In the other direction the maximizer has E log(y/p) above
log(a/p)−8.1 > 1.874 bits. This divergence is convex in w.
The vertices of the simplex cut by the upper bounds 1/N are uniform
N-subsets, since two fractional coordinates permit a transfer.
Some such subset therefore has divergence above log(a/p)−8.1.
Jensen gives mean intersection including repeats above k/2^8.1.
Removing the diagonal gives more than

    (N k/2^8.1 − m)/(N−1) > .360.

## Entropy recovered from a trimmed description

Draw t iid labels with law w, forming a random sequence S. Erase
all marks on each occurrence after the first of a repeated label.
Use unused distinct labels with empty marks in those slots for
the rank argument. For every site with at least two surviving hits
keep its first two. In each slot retain a uniformly random subset
of min(k,L) of its L late hits, independently across slots. Let D
be this whole description, with slot numbers but no label names.

For any fixed D let W(D) be its prior mass times the forced-rank
weight of [RadiusForcedPairs](RadiusForcedPairs.md). Use the slot
prior of [RadiusSlots](RadiusSlots.md) with one ordinary Bernoulli
branch. Discard paths choosing more than k late hits in any slot.
The expected total W over realizable descriptions is at most one.
On the good event for this trial, that sum is at most 2²⁸⁰. All
descriptions in the support of D are realizable, hence

    280 ≥ E log W(D) + H(D)
        = E log W(D) + H(D | S) + t H(w) − H(S | D).

The inequality is Gibbs' inequality after normalizing the weights.
The conditional entropy H(D | S) is exactly the expected sum of
log binom(L,min(k,L)). It counts the trimming choices once.

A slot naming k sites identifies its original sampled label by
interpolation against the fixed table. All named hits came from
the original label, since erased slots are empty. If a slot names
fewer than k sites, it lost no hits to late trimming. This uses
all the first hits paired by **later** slots. Thus at least m−k+1
of its original marks were erased or became singletons. Write J
for the original singleton count and R for the number of repeated
occurrences erased. Erasure adds at most mR new singletons and
removes mR marks. The number of unidentified slots is at most

    (J + 2mR)/(m−k+1).

Given D their indices are known. Allow each up to log M < 77 bits.
Since E J = tm E (1−y)^(t−1) and E R ≤ binom(t,2) δ for collision
bound δ, we may add to the expected log score

    t [76 − 6 log(a/p) + 6h − 77m E (1−y)^(t−1)/(m−k+1)]
        − 154m binom(t,2) δ/(m−k+1).

Here H(w) ≥ 76 − 6 log(a/p) + 6h by uniform comparison. This
credit can be dropped entirely by nonnegativity of mutual information.
Each trial fixes that choice in advance. It does not depend on S.

## Other score terms and verification

Use the first-pair and late odds of RadiusSlots. With no auxiliary
branches there is no branch debit, and the sequential exposure of
[RadiusSequential](RadiusSequential.md) needs no rank enumeration.
For x = L/m and b = min(x,a), use

    log binom(L,mb) ≥ m [β(x−b) + .69 ((1−a)(x−b) − (x−a)²)].

The checker verifies every integer L above k with β the rounded-down
full chord log binom(m,k)/(m−k). Below k the correction is nonpositive.
Each group can lower β and omit the correction. With the correction,
the coefficient on b after subtracting .69(1−a) must stay nonnegative.
The correction has absolute slope at most two, so add two bits to
the [deletion price](RadiusSplit.md) per erased mark. The identity
debit above is additional.

Use the centered corrections of RadiusSlots and the conditional
clipping quadratics at η = 1/6. Round both exponential powers upward
to hundredths. For a hit tail u, corrected square J' and variance
term v as in [RadiusRungs](../Radius.md), the conditional quadratic
uses J' + v/6. The upper bound on the centered second moment uses

    (5J' + u)/6 − 2au + a² + 5v/36.

This same upper bound pays for the negative square in the trimming
correction. The interval kernel rounds the combined correction down.

Run `python radius_slots.py --reveal` with assertions enabled, NumPy
and GCC. The [driver](../radius_slots.py) checks the [certificate](../radius_reveal.jsonl.gz)
using the shared [integer kernel](../radius_slots.cpp). Bands of width
.30 cover indices 1–8 and 28–34 only, since 0 ≤ h ≤ log(a/p) < 10.2.
As in RadiusSpectral, clamping y from below at 10⁻¹⁰ in the log
constraint loses at most 10⁻¹⁰ n/(em ln 2) < 10⁻⁶ in the mean.
The entropy credit uses the lower band endpoint with an extra
102 units at scale 2²⁴ deducted per slot.

Index zero splits at E z = .08 in each band. The trial field before
the groups enables identity credit. The last group field enables
the quadratic trimming correction. There are 38 leaves, 99 trials
and 36,020 interval checks. Of these trials 83 use identity credit.
Setting only their identity fields to zero makes the original weights
fail in band 2. This sensitivity check does not exclude other proofs
of the same bands.

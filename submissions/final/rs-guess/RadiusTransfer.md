# Larger decoding radii by random restriction

Use the [13/10/8 domains](notes/RadiusExceptional.md). These are
ordinary list bounds, with **no assumption on affine rank, overlap
or derivatives**. Locations are independent uniform draws from a
field of size 2⁶⁴. Distinct tuples of polynomials of degree below k
over an extension each mark m agreements with a common table, with
distinct locations on the union of marks. All choices may follow
the draws.

For the [1/0/1 BEEP plan](RadiusBEEP.md) the following three
bounds hold together except with probability below 2⁻²⁵⁹.
The radii are 1−m/n before the separate repeat allowance.

| Layer | n | k | m | Cap | Marked radius | Target m |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 13,369,344 | 24,838 | 66,160 | 2⁹⁵ | 99.50514% | 45,000 |
| L1 | 5,242,880 | 1,556 | 5,600 | 2⁷⁷ | 99.89319% | 3,180 |
| L2 | 2,621,440 | 101 | 510 | 2¹¹⁶ | 99.98055% | 230 |

The L0 and L2 source radii were 99.50329% and 99.97952%.
L1 uses the existing theorem on a shorter domain, with no gain.
The target column remains open. [Shortening on L2](RadiusShorten.md)
reduces the gap to 267 marks at a cap of 2¹³⁴
with the same extra sample. Without that sample, repricing to 2⁸¹ gives
a bound at 527 marks on this domain. Adding a separate initial L1
sample gives [5,450 marks at 101 bits](RadiusMiddle.md) by working
directly on the smaller domain.

## Transfer lemma

Suppose a bound 2ᵇ at w marks on a sites has failure probability
at most ε. Let n ≥ a and m ≥ w. For a uniform a-subset of n indices
let p be the probability of retaining at least w of m specified marks.
Let q bound the probability of this happening for both members of
any distinct pair of labels. It suffices to consider mark sets
intersecting in at most h = k−1 sites, by the root bound in a lane
where the labels differ.

For a proposed larger cap 2ᴮ put τ = 2^(b−B). If p > τ, the new
failure probability is at most ε times the smaller of

    1/(p−τ),     (q + 2^(−B))/(p−τ)².                         (1)

Indeed, on a bad domain fix a finite witness with N > 2ᴮ labels.
Let X be the fraction retaining at least w marks under a random
restriction. Conditional on the original domain, E X = p and
E X² ≤ q + 1/N by counting ordered pairs including the diagonal.
On X > τ the restricted domain violates the old theorem. Writing
I for that event's indicator, p−τ ≤ E[X I] ≤ E I, and also
(E[X I])² ≤ E[X²] E I. This proves both estimates after averaging
over domains, since the restricted draws in index order have the old
iid law. The conditioning uses no independence between labels.

### Keeping all marks

For m = w use

    p = binom(a,m)/binom(n,m),
    q = binom(a,2m−h)/binom(n,2m−h).

The union of two mark sets has size at least 2m−h. On L2 take
a = 2,490,368. The [510-mark bound](notes/RadiusRipple.md) has
b = 76 and ε = 923 · 2⁻²⁸⁰. Here p is about 2^(−37.74) and q/p²
is below 169. The second multiplier in (1) is below 270 for
B = 116. The first would exhaust the exception budget.

For the alternative B = 81 use m = 527 and the first multiplier.
The hypergeometric probability p exceeds 1/32 + 1/885, so the
multiplier is below 885.

## L0 with some marks lost

Apply the [62,500-mark theorem](notes/RadiusStep.md#main-bound-at-62500-agreements)
with a = 12,582,912, b = 77 and ε = 9,243 · 2⁻²⁸⁰. Set
h = 24,837. The following argument bounds q by one exponential
tangent, without a search over overlap sizes.

**Maximum overlap.** The joint probability is nondecreasing in
the size of the intersection. To increase it by one, take a site
unique to each set and move the second set's mark onto the first
site. Condition on the restriction outside these two sites.
When exactly one site is retained, the two equally likely choices
change from opposite bits to equal bits. For the two increasing
success indicators the change in expected product is half the
product of their increments. With zero or two sites retained there
is no change. Thus use overlap h.

**Conditional probability.** Let X now count retained sites in the
intersection. Given X = x, each set survives with probability

    f(x) = H(n−h, a−x, m−h, w−x),
    H(N,A,d,l) = Σ_{i≥l} binom(A,i) binom(N−A,d−i) / binom(N,d).

The two private parts are disjoint, so joint success given x is at
most f(x)². Indeed given the count retained in one private part,
the conditional chance for the other decreases in that count by
coupling nested uniform subsets. An increasing and a decreasing
function of one count have nonpositive covariance, by multiplying
their differences on two independent copies.

**Tangent.** The positive values of f have nonincreasing successive
ratios. To see this, write d = m−h. When x increases by one, one
success in the population becomes a failure and the threshold
decreases by one. Only samples omitting the switched item and
previously one short become successful. Thus

    Δ(x) = f(x+1)−f(x)
         = binom(a−x−1,w−x−1) binom(n−h−a+x,d−w+x+1) / binom(n−h,d).

On the positive range the successive ratio of Δ is

    (w−x−1)/(a−x−1) · (n−h−a+x+1)/(d−w+x+2).

Both factors decrease for these parameters. Since f(0) = 0 and
positive increments form a suffix, summing
Δ(x+1)Δ(i) ≤ Δ(x)Δ(i+1) over 0 ≤ i < x gives
Δ(x+1) f(x) ≤ Δ(x) f(x+1), proving the claim.

Set z = 23,510 and r = 421/400. The checker verifies
f(z+1) ≤ r f(z) and r f(z−1) ≤ f(z). Hence f(x) ≤ f(z) r^(x−z)
everywhere. Write r^(2X) as the product of 1+(r²−1)I over the h
common sites, where I is a site's retention indicator. Expand and
take expectations. Each specified i-subset survives with probability
at most (a/n)ⁱ, by multiplying the conditional inclusion probabilities.
Since joint survival is bounded by E f(X)², we may take

    q = f(z)² r^(−2z) (1 + (a/n)(r²−1))ʰ.

With p = H(n,a,m,w) and B = 95 the second multiplier in (1)
is below 190. Since 2⁻¹⁵ < p < 2⁻¹⁴, the first would exceed 16,384.
This leaves 17 bits of slack against the 112-bit BEEP cap.
For each tail the checker starts from the exact first mass, advances
128 terms by consecutive binomial ratios and bounds the rest by a
geometric series using the last ratio. The ratios are decreasing.
Floor and ceiling division at scale 2¹²⁸ enclose all four tails.

## Budget and reproduction

Pad L1 by independent unused draws to 6,029,312 sites, then apply
[the 5,600-mark bound](Radius.md) at cost 2,381 · 2⁻²⁸⁰.
A violating witness survives every padding. The main three rows cost

    9,243 · 190 + 2,381 + 923 · 270 = 2,007,761 < 2²¹

units of 2⁻²⁸⁰. Including the alternative L2 row and the
[225-jet transfer](RadiusJetCounts.md#optional-transfer-from-a-smaller-domain)
still costs less than 2²² units. These calculations are for the
list events only.

Run `python radius_transfer.py` for the integer comparisons. The
three source certificates replay with `python radius_slots.py --step`,
`python radius_slots.py --rungs` and `python radius_blend.py 2 --ripple`.
For formalization isolate the pair comparison, the one-dimensional
covariance inequality, log-concavity by summing increments, and the
geometric tail bound. Each uses only finite sums and rational order.

## Distance to a draw reduction

Run `python radius_budget.py --transfer` for the same domains and
the main list caps above, with one extra initial sample on L0 and L2.
The model prices caps 95/77/116 in bits, adds the 20 repeat
positions, checks the probe reserve
and uses the geometric waiting times for mandatory searches. The
last column uses the directed matrix calculation in
[radius_tail.py](radius_tail.py).

| Draws | Mean mandatory trials | Probability above 28.3 million |
|---|---:|---:|
| 13/10/8 | 2,157,468,053 | .999988 |
| 14/11/9 | 2,959,679 | .000000949 or less |

This rules out using these agreement thresholds with the proposed
13/10/8 search budget. The comparison excludes optional searches,
nonce exhaustion and timings. It gives no new proof-size claim.

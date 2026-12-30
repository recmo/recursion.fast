# A two-sided bound at the prefix cutoff

This extends [RadiusBasis](RadiusBasis.md) with the same model.
Draw n points independently and uniformly from Q = 2⁶⁴ distinct
field elements. Each label is a distinct polynomial tuple of degree
below k, marking m matches to a common table. Require distinct
locations on the marked support. All these choices may follow the
draws. The list cap H stays at 2⁷⁷ on L0 and L1 and 2⁷⁶ on L2.

| Layer | n | k | Old m | New m | ρ | u |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 97,000 | 93,500 | 1.143 | 8 |
| L1 | 3,801,088 | 1,556 | 7,100 | 6,750 | 1.200 | 6 |
| L2 | 2,752,512 | 101 | 636 | 590 | 1.334 | 4 |

## Two ranges of width

Take the maximizing sublist from RadiusBasis, with prefix width w
covering b = ρk marks on average. Write a = k/m, A = b/m. A uniform
retained label has fractional prefix count c ≥ k. Its normalized count
C = c/m satisfies

    E (C−J)₊ ≤ Aᵘ (u−1)^(u−1) / (uᵘ J^(u−1)) = e

for J = 13/25, by maximizing A r^(1−1/u) − Jr over r ≥ 0 as in
RadiusBasis. This uses the fractional count throughout.

Split at w = 2b. In the narrow case w ≤ 2b add the width adjustment
of [RadiusShift](RadiusShift.md), since E_* P/y = w/m ≤ 2A.
Here E_* chooses a uniform mark of a uniform retained label, P
indicates prefix membership after splitting the last site's mass,
and y is the site's frequency. In the wide case w ≥ 2b, comparison
with the full list improves the size guarantee to H(2m/n)ᵘ.
This reduces the cost of sampling a label twice in all three trials.

## Separating the two sides

Fix i predecessors sampled independently with replacement. Let L
be the number of marks of the current independent label hit by at
least two predecessors. Write v(y) = Pr[Bin(i,y) ≥ 2]. For a fixed
current label U, denote averaging over its marks by E_U. Then
μ = E[L/m | U] = E_U v. Take an actual frequency cutoff θ for the
prefix, and put z = v(θ). The function v is nondecreasing. Thus

    μ−a = z−a + X−Y,
    X = E_U P(v−z) ≥ 0,     Y = E_U (1−P)(z−v) ≥ 0.

A split site has v = z. The cross term −2XY is nonpositive.
Cauchy–Schwarz on the two separate sets gives

    X² ≤ C E_U P(v−z)²
       ≤ J E_U P(v−z)² + (C−J)₊ (1−z)²,
    Y² ≤ (1−C) E_U (1−P)(v−z)²
       ≤ (1−a) E_U (1−P)(v−z)².

In the first line we used E_U P(v−z)² ≤ (1−z)². Expand the square,
keeping the linear term in X−Y exactly. Averaging over U gives

    E (μ−a)² ≤ E_* [(v−a)² − ((1−J)P + a(1−P))(v−z)²]
                 + e (1−z)².

This saves a term on both sides of the cutoff. The assumption
c ≥ k is essential to the outside saving. No independence of marks
within a label is used.

## A check for a whole band

For θ in [l,h], let z₋ ≤ v(l) and z₊ ≥ v(h) be the directed
binomial bounds. Set

    T(v,P) = (v−a)² + a v(1−v) + n/(4mN) + e(1−z₋)²
             − (1−J) P (v−z₊)₊² − a(1−P) (z₋−v)₊².

The expected conditional variance bound of RadiusShift gives
E (L/m−a)² ≤ E_* T(v,P), for retained size at least N. Hence
for every d > 0,

    E min(L,k)/m ≥ E_* [(v+a)/2 − d/4 − T(v,P)/(4d)].

For P = 0 or 1 the integrand is concave in v. To see this without
splitting at the cutoff, use (x₊)² = x² − ((−x)₊)² for each
subtracted square in T. The remaining quadratic coefficient is
J−a inside and 1−2a outside, both positive. The added squared
positive part is convex, so T is convex as well. This gives
[an endpoint lower bound](../RadiusL2Chord.lean) on any interval
of binomial probabilities. A fractional P mixes the two sides.
The checker rounds the base quadratic down and adds a rounded-down
nonnegative square, using the conservative pivots z₋ and z₊.
This replaces the offset calculation for trimmed patterns. Prefix
and interpolation trials are unchanged.

## Certificate data

Use Python with assertions enabled in this directory.

    python radius_blend.py 0 --cut
    python radius_blend.py 1 --cut
    python radius_blend.py 2 --cut
    python radius_holdout.py --cut

Each file `radius_cut*.json` contains m, narrow N, 1000β,
the narrow bands, wide N and the wide bands. Narrow bands have
a width multiplier after the support multiplier. Trimmed rows
carry the d values with no offset vector. L2 stores each run of
identical d values as [count, value], totaling t−1 values per row.
The other fields use the RadiusBasis conventions. L0 and L1 retain
their ε and λ. On L2 use ε = .1055 and λ = .3341, since
3³/4⁴ < .1055 and 1.334⁴ · 3³/4⁴ < .3341. The single exponent
u = 4 applies at every width, with (1−1/u)ρ = 1.0005 ≥ 1.
Thus the complement argument in RadiusBasis guarantees at least
k prefix marks even after rounding down. The base retained size
bound is H(m/n)⁴ and the wide case gains a factor of 16.

| Layer | Width | N | β | Bands | Trials |
|---|---|---:|---:|---:|---:|
| L0 | Narrow | 309,070 | 1.136 | 22 | 49 |
| L0 | Wide | 79,122,352 | 1.136 | 37 | 125 |
| L1 | Narrow | 4,738,977 | 1.010 | 25 | 52 |
| L1 | Wide | 303,294,636 | 1.010 | 38 | 153 |
| L2 | Narrow | 159,503,725 | .786 | 31 | 76 |
| L2 | Wide | 2,552,059,616 | .786 | 47 | 250 |

Each band combines nonnegative trial weights with the same
280-bit reserve and support adjustment as in RadiusBasis. The
sublist and prefix are common to these trials. The union costs at most
(174 + 205 + 326) · 2⁻²⁸⁰ < 2⁻²⁷⁰. Duplicate evaluation points
still require the protocol's separate allowance.

## Size and remaining gap

The two 50,000-sample holdouts use the same domain sizes, draw
counts and 20 extra positions as RadiusBasis.

| Seed | Baseline bytes | New bytes | Mean mandatory trials | Mean total trials |
|---|---:|---:|---:|---:|
| 769071 | 35,988.57 | 35,434.28 | 1.581 M | 23.220 M |
| 2950122 | 35,988.40 | 35,432.92 | 1.583 M | 23.186 M |

The mean of 35,433.60 bytes saves 151.35 bytes over RadiusBasis
and leaves 2,665.60 bytes to 32 KiB. Keeping L2 at 636 gave
35,486.66 bytes on the same seeds. Mandatory work falls while
mean total work rises slightly from 23.119 M to 23.203 M. This
simulation cannot determine verifier or secure-step timing.

| Layer | Draws tested | Same ticket | 26-window screen | Marks still to remove at 26 windows |
|---|---:|---:|---:|---:|
| L0 | 14 | 78,859 | 90,519 | 2,981 |
| L1 | 11 | 4,622 | 5,579 | 1,171 |
| L2 | 8 | 256 | 331 | 259 |

The screen from RadiusShift spends every remaining trial on one
layer after mandatory work elsewhere. Its targets cannot be used
together. At 93,500 marks a 14-draw L0 ticket alone would require
40.80 million trials in expectation.

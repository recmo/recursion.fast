# Global slope bounds and simple roots in the same sample as the dependencies

Use independent uniform evaluation points from a set of 2⁶⁴ distinct
field elements in characteristic two. Require distinct points on the
union of marks. All tables, labels and marks may follow the draws.
A slope is the tuple of formal derivatives at the site.

## A list bound for values together with slopes

Prescribe one value and one slope per site. The number of distinct
polynomial tuples of degree below k matching both on at least M
marked sites is at most 2ᶜ, simultaneously for all prescriptions,
except with probability at most the trial count times 2⁻²⁸⁰ per row.

| Layer | Sites n | k | M | c | Trials |
|---|---:|---:|---:|---:|---:|
| L0 | 14,155,776 | 21,734 | 42,800 | 73 | 382 |
| L1, larger middle | 5,373,952 | 1,362 | 3,260 | 76 | 1,698 |

This settles the order-two version of [RadiusJetGlobal](RadiusJetGlobal.md)
on L0 and covers L1 in the larger-middle layout. The L1 mark count
is too high for the balanced layout. Both rows also apply at smaller
domain sizes by extending with unused independent draws.

Over the algebraic closure, write each lane as g(Z)² + Z h(Z)².
The slope is h(x)² and the value then determines g(x)². Squaring
is bijective and the expanded tuple determines the original. Thus
the theorem follows from an **ordinary** list bound of dimension
k/2 for each expanded lane. Apply [RadiusStride](RadiusStride.md)
with the following substitutions. The two powers are upper bounds
for Ra and R(1−a), where a=k/(2M) and R is the moment order.

| Layer | η | N | R | Powers | Gap c−log₂N | Max slots | Bands | Leaves |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| L0 | .130 | 2²² | 7 | 1.78, 5.23 | 51 | 1,800 | 26 | 59 |
| L1 | .166 | 2²⁵ | 6 | 1.26, 4.75 | 51 | 8,200 | 34 | 243 |

Use c in both endpoint comparisons of [RadiusMoments](RadiusMoments.md).
The intervals cover the mean log₂(a/y) from zero through at least
51η in steps of 51/200. Use .72 for the extra trimming coefficient.
The integer checker verifies the endpoint comparisons, Rη ≤ 1,
the power roundings, the trimming inequality at each count, and
all combinations of clipping and frequency bounds as in RadiusStride.

### A smaller cost for repeated labels

Keep the 160-bit debit on L0. On L1 charge 74 bits per removed mark.
In [RadiusPrices](RadiusPrices.md) write cᵥ for the site constant,
gᵥ for the per-late-hit adjustment, and β for the trimming price.
Write cᵦ for the full clipped coefficient before splitting it into
cᵦ−cₐ on the late count and cₐ on the non-first count as in
[RadiusForcedPairs](RadiusForcedPairs.md). Both are nonnegative.

Delete one mark at a time from a repeated slot, with the order fixed.

* At original occupancy one nothing is lost.
* At occupancy two the site disappears. There is no late hit.
  The loss is at most cᵥ + 2β + cₐ.
* At occupancy at least three the site stays occupied. Exactly one
  non-first hit and one late hit disappear from their respective
  sets, possibly at different slots. The loss is at most
  gᵥ + β + cᵦ + 2. This includes the trimming correction, whose
  loss is bounded by the upper slope of the correction function
  times .72 at the one slot losing a late hit.

Use the same rate component at each site throughout deletion. The
checker tests both nontrivial bounds for every component. Thus the
repeat debit is at most 74 M binom(t,2)/N in expectation before
grouping consecutive labels. This argument also allows slots whose
entire marks are deleted.

## Consequences for ordinary agreement

Suppose more than 2⁷⁷ distinct labels each mark m agreements with
a common value table. At each site let y be the fraction marking it.
Let f be the probability of different slopes for two independently
chosen labels conditional on both marking the site, or zero when
y=0. Predict the most frequent marked slope at each site. Conditional
collision probability is at most that largest class fraction. Therefore

    D = Σ y f ≥ d = (1−2^(c−77))(m−M+1).

Indeed at most 2ᶜ labels agree with the prediction on M marks.
This bound uses no frequency, intersection or correlation assumption.
For balanced L0 it forces over 11.70% of marks outside the most
frequent slope, even for highly uneven tables.

### A joint constraint at the 13/10/8 targets

Now also assume Σ y² ≤ 1.02 m²/n as in [RadiusStress](RadiusStress.md).
A simple site has two sampled marks whose slopes differ. The
following counts hold in **one sample** of t distinct labels in
each row. The excess is the lower bound on d_coeff − (K−T)₊
from RadiusStress, where d_coeff is the transcendence degree of
the anchored coefficients. The same lower bound applies to the
number of dependencies after retaining any min(K,T) test rows.

| Layout | Layer | n | m | t | Mean simple sites at least | Simple sites in sample | Excess |
|---|---|---:|---:|---:|---:|---:|---:|
| Balanced | L0 | 14,155,776 | 48,902 | 934 | 806,369 | 400,000 | 1,977,878 |
| Larger middle | L0 | 13,893,632 | 47,815 | 962 | 649,121 | 320,000 | 1,798,295 |
| Larger middle | L1 | 5,373,952 | 3,269 | 4,936 | 545 | 270 | 516,315 |

For both L0 domain sizes and the larger L1 domain, the joint
exception probability is below 2⁻²⁶⁸. Charge the L0 slope bound
twice for possibly separate domains, the L1 bound once, and five
fixed-pattern trials including the two below, totaling 2,467 · 2⁻²⁸⁰. No independence
between layouts is needed.

### Counting simple sites

Sample t labels independently with replacement. Let S count simple
sites. With H(y) the probability of at least two hits, the first two
hits give E S ≥ Σ f H(y). For t in the table and y>0,

    y²/H(y) ≤ y² + 4/t².

To see this put L=ty/(1−y) for y<1. Then H/(1−H) equals
((1+L/t)^t−1−L)/(1+L). The numerator is at least
L²(.490 + .160 L + .039 L²) ≥ L²(1+L)/4 by the first
three remaining terms and a quadratic discriminant. At y=1 the
claim holds directly. Put b=(m−d)/n ≥ 2/t. Cauchy gives

    D² ≤ E S · Σ f(y²+4/t²)
       ≤ E S · (2bD + Σ (y−b)²)
       ≤ E S · (2bD + 1.02 m²/n − 2bm + nb²).

The ratio of D² to the last parenthesis increases with D since the
constant part is nonnegative. Substitution of d gives

    E S ≥ n d² / (1.02 m² − (m−d)²).

### Preserving the excess in a sample with many simple sites

Let R be the directed lower score in RadiusStress divided by F,
including the 281-bit fee and subtracting (K−T)₊. Its nonconstant
terms are (a s + b' h)/F − (K−T)₊ with a and b' the rounded
coefficients in radius_stress.py. We use b' to distinguish it
from the preceding b. The checker verifies b' < 0 and
0 ≤ a+b' ≤ F. Adding a hit has increment zero at occupancy zero,
(a+2b')/F at occupancy one, and between b'/F and 1+b'/F
otherwise. These all lie in an interval of length one. Thus two
choices of one label, each adding m hits, change R by at most m.

Write s₀ for the desired simple-site count and W=(S−s₀)₊.
Then E W ≥ E S/2. If Wᵢ deletes label i, then Wᵢ ≤ W and
Σ (W−Wᵢ) ≤ 2S. Indeed fix a witnessing pair at each simple
site. Deleting any other label cannot destroy the witness.

Expose the independent labels in order and take martingale
differences of R and W. Their covariance is the sum of the
expectations of products of corresponding differences, by conditioning.
Given the past each product expectation equals half the mean product
of differences of the two conditional means under two independent
choices for the current label. The first difference is bounded by m.
For the second, couple the remaining labels identically and insert
the common deletion Wᵢ between the two values. Its mean absolute
difference is at most twice the conditional mean of W−Wᵢ. Hence

    Cov(R,W) ≥ −2m E S,
    E[RW]/E W ≥ E R − 4m.

The one bit beyond the 280-bit threshold pays for repeats even after
weighting, since W ≤ n, E W ≥ s₀ and
64 n² binom(t,2) < s₀ 2⁷⁷. More explicitly, on repeats the score
with only 280 bits removed is at most 64n bits. Dropping repeated
samples therefore loses less than 1/F in the weighted mean with
the 280-bit fee. Some distinct sample with W>0 attains the claimed
lower bound with that fee.

Use [RadiusForce](RadiusForce.md) on the open set where at least
s₀ sites have unequal marked slopes. A scalar projection preserves
all relevant differences. This condition is a finite union of open
conditions and is preserved by the generic slice at each selected
grid point of [RadiusDimension](RadiusDimension.md). Thus no choice
of witness pairs needs to be transmitted. The family has simple
roots at those sites, so the order-one formulas of
[RadiusQuadratic](RadiusQuadratic.md) apply there. The site count
alone does not lower-bound the rank after quotienting by the
coefficient columns. Excluding such families remains open.

### Simple sites that contribute test rows

A site with only two hits supplies no rows to the test matrix of
RadiusStress. On L0 we can require **three or more** hits and a
pair of different slopes at each counted site. This gives another
sample per layout, possibly different from the one above.

| Layout | Mean count at least | Count in sample | Excess in that sample |
|---|---:|---:|---:|
| Balanced L0 | 894,649 | 447,324 | 1,880,074 |
| Larger middle L0 | 749,917 | 374,958 | 1,702,665 |

Put r=y/(m/n). For the two L0 rows respectively take α=.60 and
.62. The binomial probability H₃ of at least three hits satisfies

    H₃(y) ≥ α r − .35(r−1)².

For r ≥ 4 the right hand side is negative and decreasing. Below 4
the checker partitions r into intervals of width 1/4096. Use the
left endpoint rounded down in y for H₃, which is increasing.
Use the right endpoint for the linear term and the point nearest
one for the square. The complement probability at the lower endpoint
x is (1−x)^(t−2) times
(1−x)² + tx(1−x) + binom(t,2)x². Round the power upward.

Conditional on the hit count being at least three, the first two
slopes differ with probability f. Thus the mean count is at least

    Σ f H₃(y) ≥ n (α d/m − .35/50),

since Σ(r−1)² ≤ n/50. Use the previous covariance argument, now
with a witness of three labels, so the penalty is 6m in place
of 4m. Use the open condition on these multiply hit sites in the
slice. At each such site the annihilator of the constant vector
and the slope vector has dimension exactly the hit count minus
two, which is positive. This does not imply that the dependencies
have nonzero residues at these sites.

Run these commands with assertions enabled in this directory.

    python radius_spectral.py --slopes 0
    python radius_spectral.py --slopes 1
    python radius_stress.py

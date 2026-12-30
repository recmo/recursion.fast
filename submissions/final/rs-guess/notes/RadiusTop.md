# A larger last-layer radius by choosing the k most frequent marks

On n = 2,490,368 independent uniform draws from a set of 2⁶⁴ distinct
field elements, use k = 101 and m = 530. Each label is a distinct
tuple of polynomials of degree below k marking m matches against one
common table. Require distinct locations on the union of marks.
All choices can follow the draws. The list cap is still 2⁷⁶.

The marked error radius increases from 99.97751% at 560 matches
in [RadiusAdaptive](RadiusAdaptive.md) to **99.97872%**. The protocol
separately pays a 20-position allowance for repeated evaluation points.
The new estimate has no overlap, frequency or coverage requirement.

## A second lower bound for clipped late hits

Use the sublist maximizing size divided by the fourth power of
fractional prefix width as in [RadiusBasis](RadiusBasis.md), with
b = 1.334 k. Write y_j for its mark frequencies, θ for the prefix
cutoff and P_j for the fractional membership of site j in the
prefix. For a uniform sublist member U the prefix count
C = Σ_{j marked by U} P_j satisfies

    C ≥ k,    E C = b,    E(C−h)₊ ≤ 27 b⁴/(256 h³)   for h > 0.

For the last inequality take the fraction r of members with C>h.
Their total contribution is at most b r^(3/4)−hr by the width
comparison. Maximize over r≥0. This uses the fractional prefix,
so h need not be integral.

For i independent earlier draws with replacement put
v(y) = Pr[Bin(i,y)≥2]. Let L count hits of U at sites already
hit at least twice. For any cutoff band [l,h] containing θ take
z₋ ≤ v(l) and z₊ ≥ v(h) in [0,1]. For every 0≤λ≤1,

    E min(L,k) ≥ k z₋
      + λ Σ_j y_j P_j (v(y_j)−z₊)₊
      − k (27/256) (1.334 λ)⁴ (1−z₋).                      (1)

Indeed, given U choose k of its prefix marks with greatest
frequencies, breaking ties arbitrarily. At least k whole sites are
available even if one of the weights P_j is fractional. Every
selected mark has probability at least z₋ of being late. The sum
of their positive bonuses above z₊ is at least the weighted sum
with initial weights λP_j on all its prefix marks, less at most

    (λC−k)₊ (1−z₋).

To see this, reduce the weights to total at most k, losing at most
1−z₋ per unit, and maximize by filling the k largest entries.
These selected late hits always fit in min(L,k), regardless of the
other marks. Average and use the excess bound at k/λ for λ>0.
At λ=0 no tail estimate is needed. The selection only estimates
the count. The transmitted patterns still allow every choice of
min(L,k) late hits.

## Combining the estimates

Use [RadiusCut](RadiusCut.md) on any predecessor count where its
quadratic bound is preferable. Both arguments lower-bound the
same iid expectation. Their choice for each count is fixed in the
trial. Use the same repair for repeated labels and identity credit
as [RadiusIdentity](RadiusIdentity.md), which apply to the actual
clipped counts before taking lower bounds. The adaptive interpolation,
ordinary interpolation and prefix trials of RadiusAdaptive are
unchanged. The trimming chord uses β=.857, checked directly from
the integer binomial coefficient.

Run `python radius_blend.py 2 --top` with assertions enabled.
In a trimmed trial a positive parameter specifies the old tangent.
A nonpositive parameter d uses (1) with λ=−d/10⁸. The checker
uses the lower and upper probabilities at the band endpoints.
It rounds the tail charge up. Division by m in the site-law sum
gives (1) since site j has mass y_j/m. In the integer kernel the
new row has zero linear and quadratic coefficients and adds the
linear positive part inside the prefix. This function is
nondecreasing in v, so taking the smaller of the endpoint bounds
is safe. All products use the same coefficient bounds and overflow
traps as RadiusAdaptive.

## Certificate and probability

The data in [radius_top2.json](../radius_top2.json) use the same three
ranges of fractional prefix width divided by b as RadiusAdaptive.
Each row covers the entire cutoff interval [0,1].

| Width ratio | Minimum sublist | Bands | Trials | Trim trials using (1) |
|---|---:|---:|---:|---:|
| 1 to 2 | 154,999,051 | 31 | 68 | 11 |
| 2 to 42 | 2,479,984,820 | 42 | 227 | 102 |
| 42 and up | 482,309,927,827,338 | 144 | 956 | 579 |

The failure bound is 1,251 · 2⁻²⁸⁰ over the evaluation draws. Combining these with
8,860 L0 and 41,451 L1 trials gives 51,562 in total. The three
duplicate allowances still fit with these below 4 · 2⁻²⁶⁴.

As a sensitivity check, take the last range and the cutoff band
[376375,381208] in units of 10⁻⁸. With interval tolerance 1/30,
the normalized lower bound is .16179. Replacing just the negative
parameters by zero gives −2.15403 at that tolerance. Thus the
frequency weighting matters for those particular trial weights.

## Modeled cost

The 15/11/9 layout still has 16,568 fixed bytes and 71,827,453
commitment permutations. The L2 ticket increases from 24,881,499,332,067
to 40,129,549,428,703. This saves about 281,704 expected mandatory
trials in the independent geometric model. The minimum widths remain
234/232/233 bits. The mandatory exhaustion bound is below 5.60 · 10⁻²²
and the mandatory tail above 28.3 million trials is below 6.32 · 10⁻²³.
For a 1% mandatory tail the individual one-draw reduction thresholds
are now 67,322 / 3,968 / 244 matches.

Run `python radius_move.py --top` for the threshold screen and
`python radius_move.py --top --extra` for the larger holdouts.
Each row averages two independent 200,000-sample holdouts with seeds
571019 and 820173. The p99 column gives the higher value rounded up.

| Optional windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|
| 24 | 34,795.40 | 21,923,042 | 26,195,161 |
| 25 | 34,786.06 | 22,638,118 | 27,243,614 |
| 26 | 34,777.37 | 23,333,434 | 28,290,903 |

No modeled holdout fell below 32 KiB. These estimates do not measure
verifier or secure-step time. The production submission is unchanged.

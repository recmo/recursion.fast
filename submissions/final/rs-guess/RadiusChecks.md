# Checking the finite inequalities

This appendix instantiates [the sequential interpolation proof](Radius.md).
Sections and symbols refer to that paper. The inputs are fixed witnesses.
No optimizer or search over candidate laws enters the proof. The main rows use the
[affine endpoint lemma](RadiusChords.md). Lean checks the conditional
clipping tables for the coarse parameters. The full score replay
remains to be formalized.

## Auxiliary rows

The [sparse version](RadiusSparse.md) uses the same auxiliary statements
and trial definition, with a [shorter proof of the clipping sum](RadiusBlocks.md).
The original replay below remains available for the tighter agreement bounds.

Read [L0](radius_ladder.json) or [L1](radius_rungs.json) in file
order, starting empty. Skip gaps at least the main m−k. A row
(g,j,L,…) uses k = j, m = j+g, and
b = 49 + floor(L log₂(nk/m²)) with the logarithm rounded down as
in the checker. The integer tests of §4 certify b independently.
Only preceding rows may be used in §2. Use W = k and D = 0.
Take q = min(.9,.19tp), r = min(.75,f/t) for the supplied f.
With probability q sample a Bernoulli-r mask conditioned on at least
two hits, whose conditioning probability is Z. This realizes
qᵢ = q r²(1−r)^(i−1)/Z and makes aᵢ constant, say A.
Replacing Aᵢ by Bᵢ in §3 gives

    n log(1−q) − PK − 8t + A s + β Σ Lᵢ + (P+R−β) Σ Bᵢ.

The original replay uses 8t here. The [two-block proof](RadiusBlocks.md)
uses the sharper 7(t−1) fee from [§3](Radius.md).

All three coefficients are positive and their sum is at most 160.
Use that deletion price and δ ≤ 2⁻⁴⁸. Write hᵢ for the two-hit tail,
μᵢ = E hᵢ. The expected s/m is E(hₜ/y). To sum the late hits, count
all successes after the first two at each site. For y > 0 this gives

    Σ_{i<t} hᵢ(y) = E[(Bin(t,y)−2)₊]/y
                  = t − (2−(1−y)^(t−1)(2+(t−2)y))/y.

The site mean is the expected sum of Lᵢ/m. The sum of tails is
increasing in y, so only its left endpoint is needed for a lower
bound, with value zero at y = 0.

For a group of predecessor counts [s,t) use
V = η(1/4 + min(2a,3/s)), omitting 3/s for s < 3.
For i ≥ 2 write Pᵢ(j) = Pr[Bin(i,y)=j]. Substituting 1−u and
using u ≤ 1 gives two expressions for the same upper bound,

    v ≤ y(1−y)^(i−2)(1+(i−1)y)
      = y [Pᵢ₋₁(0) + i/(i−1) Pᵢ₋₁(1)]
      = [Pᵢ(1) + 2i/(i−1) Pᵢ(2)] / i.

The first expansion gives v ≤ 2y and the second gives v ≤ 3/i for
i ≥ 3. For i < 2 the tail is zero. By §5 and Cauchy–Schwarz,

    E min(X,a) ≥ min(μᵢ,a) + J(|μᵢ−a|),
    J(x) = (x−√(x²+V))/2.

Bracket the crossing by μ_c ≤ a ≤ μ_d, starting at c = 1.
J is increasing and concave. Use the site average of J applied to
h_c−h_t when t ≤ c, to h_s−h_d when s ≥ d, and to zero otherwise.
In each case the mean argument is at most |μᵢ−a|, so Jensen applies.
For a trial of length t ≤ c sum the μᵢ unchanged. For t ≥ d the
sum of min(μᵢ,a) is at least

    Σ_{i<d} μᵢ + (t−d)a − (d−c−1)(μ_d−a).

Only the indices strictly between c and d can lose in the first
sum. The last certificate row excludes μ_c ≤ a on its own. This
covers all crossings without enumerating hit patterns.

## Main rows

For constraints C of nonpositive mean, center z₀ and nonnegative
vectors λ,ρ put

    J = 2z₀u−z₀² + max(0,u−z₀−λ·C,z₀−u−ρ·C)².

The maximum has mean at least |μ−z₀|. Hence E J ≥ μ² and
E_history S² ≤ E(J+ηv). Choose one integrand per slot and threshold,
before taking site means, to lower-bound the mean clipped fraction.

* a u by the chord.
* (u+a)/2 − (d+M/d)/4 for any d > 0, where
  M = (1−η)J+ηu−2au+a²+η(1−η)v. By §5 its mean bounds
  E(X−a)² above. Use 2|X−a| ≤ d+(X−a)²/d.
* c+b u−h(J+ηv) for h ≥ 0 whenever c+bS−hS² is a conditional
  lower bound.

For the last test use power D = 10 on L0 or 7 on L1. For r > 1
put λ = D ln r. The conditional mean of min(X,a) dominates

    aS,
    (S+a−√((S−a)²+ηS(1−S)))/2,
    a − r^(Da)(1−S+S/r)^D / (exp(1)λ),
    S − r^(D(1−a))(S+(1−S)/r)^D / (exp(1)λ).

The last two use the indicator consequence of (2) in §4 and
max(x,0) ≤ exp(λx)/(exp(1)λ).

**Checking a whole chord.** Write z for a proposed lower bound at
S. The second-moment test needs no square root. Set Y = S+a−2z.
At the two endpoints require Y ≥ 0 and

    Y² ≥ (S−a)² + η S(1−S).

For the mixed term, with subscripts 0,1 for the two endpoints,
check the same bilinear inequality

    2Y₀Y₁ ≥ 2(S₀−a)(S₁−a) + η(S₀(1−S₁)+S₁(1−S₀)).

Multiply these three checks by (1−t)², t(1−t) and t² respectively,
with the mixed check in the middle. Their sum proves the test
everywhere on the chord. This avoids a separate convexity argument
for a square root.

Both exponential tests use the same calculation. Use X,S,a for
the first one and 1−X,1−S,1−a for the second, adding S+a−1
to the resulting lower bound in the second case. For any upper
bound C on exp(λa)/(exp(1)λ), check z + C(1−S+S/r)ᴰ ≤ a at
both ends. Convexity of the natural power on the nonnegative axis
gives the interior inequality.

For Q(x) = c+bx−hx² and interval [l,r], take lower endpoint
values U,V from the **same** concave function. Set
A = U−Q(l), B = V−Q(r). At x = (1−t)l+tr the chord minus Q is

    A(1−t)² + (A+B−h(r−l)²)t(1−t) + Bt².

One chord can serve every quadratic in a layer. For each one
check A,B ≥ 0 and, writing D = h(r−l)²−A−B, check

    max(D,0)² ≤ 4AB.

Indeed for u = 1−t and v = t,

    (Au²+Bv²)² − (max(D,0)uv)²
      = (Au²−Bv²)² + (4AB−max(D,0)²)u²v² ≥ 0.

Both quantities being squared on the left are nonnegative. Taking
the inequality before squaring proves the claim. This allows a
negative middle coefficient and needs no square root computation.
[RadiusChord.lean](RadiusChord.lean) checks this implication.

The [checker](radius_moments.py) looks for a right endpoint where
one concave function works for all 185 supplied quadratics, then
starts the next interval there. Only coverage and the inequality
on each chosen chord matter. The search need not find the longest
possible interval. The coarse rows need 59 and 76 intervals,
respectively, giving 60 and 77 endpoints. These are intervals in
the conditional mean S. They are separate from the frequency cells
used to sum trial scores. Rational upper bounds
for powers are verified by raising both sides to integer powers.
The [cost lemma](RadiusCost.lean) uses Mathlib's bounds on exp(1)
and ln 2 and the directed binary logarithm. In detail let r = j/4.
Let L be the certified integer lower bound on 2²⁴ log₂ r. Supply
n,d,H with d positive, Da ≤ n/d and

    jⁿ (10⁷)ᵈ ≤ Hᵈ 4ⁿ.

Then r^(Da) ≤ H/10⁷. The certified multiplier is

    C = (H/10⁷) / (2.71828 · D · .693147 · L/2²⁴).

For the complementary case use 1−a in the exponent test. No
logarithm of a rounded endpoint is needed. The [Lean checks](RadiusEndpoint.lean)
operate on the exact rational values of the scaled endpoints.

The [generated theorems](radius_chord.py) take an arbitrary binary
site function and a maximizing law with the specified A,B. Each
returns the conditional clipping inequality for every row in the
corresponding 185-element table. In particular, maximality is needed
on the entire simplex for the [indicator moment](RadiusIndicator.lean).
The local comparison alone suffices for the variance. To see the
moment directly, write q = DB/A ≤ 1 and use the perturbation

    hⱼ = exp(−D ln(r) fⱼ / (mA)),   fⱼ ∈ {0,1}.

The label product of hⱼᴬ is exp(−D ln(r) X). The site mean of
hⱼ^(mB) is 1−S+S(1/r)^q ≤ (1−S+S/r)^q by concavity. Apply
maximality as in §4 and cancel the B-th power. Complementing f
supplies the other direction with no new moment calculation.

For the main tests split E log₂(a/max(y,10⁻¹⁰)) into 24 bands
of width .27 or 28 of width .30. Its range is [0,log₂(a/p)] by
the [log tangent bounds](RadiusBand.md). The original search
retains a 10⁻⁶ debit on the lower constraint. The current coarse
replay removes it.
First cut on E z as in §4, then on means of two-hit tails.
The sign of the first cut alone selects the collision denominator.
The remaining constraints are p/y−1 and y−a. Each leaf checks a
positive combination after normalization of trial scores by K.

## Reproduction and scope

With assertions enabled, NumPy and GCC, run from this directory

    python radius_slots.py --core --chords
    python radius_slots.py --rungs --chords
    python radius_blend.py 2 --cut  # separate L2 input

The [driver](radius_slots.py) checks the [auxiliary inequalities](radius_lift.py)
and uses the [interval kernel](radius_slots.cpp) for the
[L0](radius_partition.jsonl.gz) and [L1](radius_rungs.jsonl.gz)
trees. The fixed certificates need no optimizer to replay. The [affine bounds](radius_chords.hpp)
use one common interpolation parameter for all terms of the leaf.
Run without `--chords` to reproduce the original independent bounds.

| Layer | Auxiliary rows | Main leaves | Original visits | Affine visits | Accepted intervals | Distinct accepted intervals |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 20 | 559 | 1,831,872 | 90,840 | 49,333 | 573 |
| L1 | 8 | 318 | 1,293,766 | 59,146 | 31,958 | 821 |

A visit is one attempted interval for one leaf, including failed
attempts before bisection. The original method takes independent
extrema for each term and evaluates one sum. The affine method
evaluates at most two sums per visit. Only the accepted intervals
are needed for a certificate, with two endpoint sums per interval.
The final column counts each accepted [l,h] once per layer, regardless
of how many leaves use it. It measures the number of different
binomial recurrences needed if all results are shared.

[Grouped clipping](RadiusGroups.md) sums the endpoint scores by runs
and compares the resulting proof obligations with the current Lean
certificate. Use `--check-groups` to replay the comparison on this cover.

The [smaller trees](RadiusSparse.md) reuse these checks with wider
bands and higher agreement thresholds. Add `--sparse` to the L0 or L1
command to select those witnesses.

[A global test](RadiusGlobal.md) replaces subdivisions by a single
binomial average. Exact representation of all tails alone would require
at least 2,069,590 coefficient positions across these leaves. The same
note derives a necessary trial length for weaker agreement targets.

The L2 check uses the [two-sided cutoff](notes/RadiusCut.md#certificate-data)
on 21 blocks. Its 41 bands use 143 trials. Extend the 19-block domain
by independent unused draws. A violating list on the original sites is
still a witness on the extension with arbitrary new table values.
Therefore the failure probability cannot increase on restriction.

## L2 with the same fresh rank test

Here is the short dependency path for the L2 calculation. It avoids
generic slices, algebraic closures, degree bounds for varieties and a
separate covariance theorem. The three trial types in
[radius_cut2.json](radius_cut2.json) use a single prefix and the
same fresh-site estimate as §1. The letters below are local to L2.

Take n = 21 · 2¹⁷, k = 101, m = 590, b = 1.334k. Maximize M/w⁴
over nonempty sublists, where M is their size and w is the minimum
fractional width covering b marks on average. Use the most frequent
sites first, splitting at most one. For frequencies y and prefix
indicator P, split the boundary site's mass accordingly. Then

    b ≤ w ≤ nb/m,    M > 2⁷⁶(wm/(nb))⁴,    E P = b/m.

Here E uses site masses y/m. Write c for a label's fractional prefix
count. For any nonempty subset of labels of relative size r and
mean count z, we have rz⁴ ≤ b⁴. This is immediate for z ≤ b.
For z > b, scale the prefix by b/z and use optimality on the subset.
For any h > 0 use the identity

    27z⁴ − 256h³(z−h) = (3z−4h)²(3z²+8zh+16h²) ≥ 0.

Thus the sum of c−h on any subset, divided by M, is at most
27b⁴/(256h³), including for the empty subset. Take h = 3b/4.
The full list attains equality because its mean is b. Removing a
label cannot increase the sum, so each c ≥ 3b/4 ≥ k. Taking the
subset where c > h instead gives, for any h > 0,

    E_labels (c−h)₊ ≤ 27b⁴/(256h³).

Round the boundary site randomly, preserving its mean. Counts remain
at least k and this excess bound is unchanged at integer h. The narrow
case w ≤ 2b uses E(P/y) ≤ 2b/m. Otherwise the size bound improves by
16. The checker uses M ≥ N with N = 159,503,725 or 2,552,059,616.

**Common rank rule.** With at most D parameters left, each specified
fresh pair earns F = log₂(Q/(k+W)) and the total rank debit is at most
D log₂(Q/W), by §1. The same proof allows positive real W, since
only the one-step weight uses W. Expose all non-pair sites first.
The description is chosen before observing the locations, so every
remaining pair still has its fresh uniform location. Distinct tuples
in a witness ensure the path survives.

**One dimension bound.** At the sites revealed before the pair
tests, let Hᵢ be the marks in slot i. Subtract the first polynomial
and fix that slot at zero. Of the sites in Hᵢ let eᵢ have an earlier
mark. In slot order, the earlier slots determine the values at these
eᵢ sites. Record only the coefficients of degrees eᵢ through k−1.
These determine the polynomial uniquely since the difference between
two candidates has degree below eᵢ and vanishes at eᵢ distinct sites.
The recording is linear and injective. Thus

    D ≤ Σ_{i>1} (k−eᵢ)₊ = (t−1)k − Σ_i min(k,eᵢ).

* **Interpolation.** Specify the prefix and k marked sites per slot
  there. Then k−eᵢ counts sites first marked in slot i. These sets
  are disjoint, and the first slot uses k sites, so D ≤ j−k for
  prefix size j. Apply the common rule to outside pairs. This proves
  the [interpolation score](notes/RadiusBasis.md#interpolation-trial)
  directly, even without the checker's log₂(n+1) debit.
* **Stars.** A star joins all hits at a site to the earliest hit.
  It contributes its size minus one to Σ eᵢ. Use
  X = floor(56.2 · 2²⁴)/2²⁴ and W = Q · 2^(−X). The one-step
  factor is at most k/Q + 2^(−X) ≤ 1.51 · 2^(−X) because
  101 · 2^56.2 ≤ .51 · 2⁶⁴, checked by raising to the fifth power.
  Only prefix sites send stars, so the lost edges cost at most X
  times the prefix excess at k.
* **Trimmed masks.** Use the ordinary mask of §§1–3 alone. It has
  full mixture mass. Give the first pair and the subsequent hits
  the constant-price prior from the auxiliary rows above. Drop the
  nonnegative (P−F)(Aᵢ−Bᵢ) bonus, where P here denotes the rank
  price of §1. The chord of log₂ binom(L,k) gives β = .786.
  This yields the [trimmed score](notes/RadiusBlend.md#trimmed-trials)
  directly, even without the checker's log₂(K+1) debit.

For the [star and pair prices](notes/RadiusBlend.md#prefix-trials)
use the excess at k bounded by .3341k. Keep every position, erasing outside hits on
repeated occurrences in interpolation and all hits on repeats in the
other two trials. In interpolation each position keeps its k inside
marks. Only the endpoints of a fresh pair need distinct labels, so
the interpolation loss needs just 64 bits per deleted outside hit.
The respective deductions for interpolation, stars and trimming are
65, 83 and 132 times m binom(t,2)/N. The star bound counts a disappearing
two-hit star at most X plus the log of its budget, using the probability
of that mask at most one. A surviving star of rate r loses
X + log₂(r/(1−r)), including the change in mask mass. This is
below 83 since X ≤ 56.2 and r ≤ 1−10⁻⁸ for the supplied rates.
The checker compares fifth powers for each rate.

**Variance for trimming.** Fix the current label U. Two of its
marks have positive frequencies x,y and joint frequency q. Let
v,w denote their probabilities of being hit at least twice by the
predecessors, and V(v) = v(1−v). Twice the covariance of the two
late indicators is at most q(V(v)/x + V(w)/y).

To prove this for any two hit thresholds, expose one predecessor.
The conditional probabilities are affine in the two hit bits, with
nonnegative slopes b,d because a hit lowers the remaining threshold.
Twice the covariance of these conditional means is bounded by

    2bd(q−xy) ≤ q[(1−x)b² + (1−y)d²].

If q ≤ xy this is immediate. Otherwise use 2bd ≤ b²+d² and
q−xy ≤ min(q(1−x),q(1−y)). The right side is exactly q times
the sum of the variances of the conditional means divided by x and
y respectively. Induct on the remaining draws and add the expected
conditional covariance. The variance decomposition gives the claim,
starting with zero covariance for no draws.

Sum over ordered pairs in U, including the diagonal. For a fixed
mark of frequency x the row sum of q is at most kx + m/M. A drawn
label other than U shares at most k marks with U, and U itself is
drawn with probability 1/M. Divide by m² and average over U. The
first term gives (k/m) E V(v). For the second use V(v) ≤ 1/4 and
E(1/x) ≤ n/m, giving n/(4mN). The
[two-sided square bound](notes/RadiusCut.md#separating-the-two-sides)
then supplies the clipping integrand. Combine the two frequency
ranges with masses b/m and 1−b/m, using the same leaf rule as §6.

**Lean coverage.** [Greedy selection](RadiusL2Prefix.lean) and
[sublist optimization](RadiusL2Select.lean) give the input for the
[fourth-power bound](RadiusL2Excess.lean), [rounding](RadiusL2Round.lean)
and [size estimates](RadiusL2Size.lean). The [frequency law](RadiusL2Law.lean)
includes the inverse-frequency inequalities on the positive support.
The [two-sided inequality](RadiusL2Split.lean) gives the
[averaged square of the conditional mean](RadiusL2Mean.lean)
with J = 13/25 and e = 20399265707270/10¹⁶. The [one-draw bound](RadiusL2Coin.lean)
and [induction](RadiusL2Cov.lean) give the [variance estimate](RadiusL2Variance.lean).
[Selection.trim](RadiusL2Trim.lean) proves the expected clipping
bound for independent draws for every predecessor count, and
[band_endpoints](RadiusL2Band.lean) reduces the integrand to the
two endpoints on each side. [The dual bound](RadiusL2Dual.lean)
and [region selection](RadiusL2Mix.lean) show that valid band bounds
give a trial with positive expected score and sufficient list size.

**Interpolation credit.** Let dₕ = log₂(h/(h−k)) for h > k.
For k ≤ c ≤ m, telescoping gives

    log₂ binom(c,k) = dₘ(c−k)
        + Σ_{k<h<m} (dₕ−dₕ₊₁) (c−k−(c−h)₊).

Both sides vanish at k and increase by dₕ at step h. The coefficients
are nonnegative. Every hinge is at an integer, so rounding the
fractional count preserves the entire right side in expectation.
Insert the excess bound at each h and the mean b. Lean checks the
[identity](RadiusL2Basis.lean) and [expected credit](RadiusL2Bonus.lean).

**From scores to list size.** Lean bounds the [pair](RadiusL2Pair.lean)
and [star](RadiusL2Star.lean) expectations and the cost of
[deleting repeated labels](RadiusL2Loss.lean). The three average-score
lemmas for [interpolation](RadiusL2Interpolate.lean),
[stars](RadiusL2Stars.lean) and [trimmed masks](RadiusL2Trimmed.lean)
each take an upper bound on the realized score after deletion.
[Trial.nonpositive](RadiusL2Trial.lean) combines them.

The [list-size reduction](RadiusL2List.lean) and
[probability reduction](RadiusL2Probability.lean) use one common
[fresh pair test](RadiusL2Fresh.lean). Lean checks the
[scalar projections](RadiusL2Frame.lean), [coefficient recording](RadiusL2Dimension.lean),
[slot order](RadiusL2Order.lean) and [edge count](RadiusL2Edges.lean).
[Frame.rank_test](RadiusL2Ready.lean) handles a fixed description.
Averaging over descriptions gives the rarity bounds for
[interpolation](RadiusL2InterpRare.lean), [stars](RadiusL2StarRare.lean)
and [trimmed masks](RadiusL2PlainRare.lean). The star sampler can
draw masks of any size. Only descriptions with at least two hits
per selected star contribute to the lower bound.

For trimmed masks the [normalized prior](RadiusL2Normalized.lean)
uses odds o = r/(1−r) and z = q/((1−q)Z), with Z an upper bound
on the probability H of at least two hits. The empty mass
e = 1/(1+zH) is at least 1−q. Each possible first pair with
zero-based second index i has mass e z o²/(1+o)^(i+1).
Summing over the i possible first indices and then over i gives
1−e. Later hits follow the ordinary draw. Full mass earns a
factor 128 per slot in the initial bound, cancelling the seven
bits per slot charged by the shared prefix argument.

[Certificate.probability](RadiusL2Certificate.lean) reduces the
probability bound to prices and coverage. The [trial proof](RadiusL2EntrySound.lean)
constructs the prior and relates each integer score to its mathematical
payoff. The [band generator](radius_l2_bands.py) selects and reweights 143 trials
from the original 326. Lean checks the following prices.

* [64 interpolation trials](RadiusL2InterPrice.lean) share a
  [bonus](RadiusL2Constants.lean) of at least 1,443,457,336 / 2²⁴.
  Sum the 488 directed logarithms just once, rounding each product down.
* [41 star trials](RadiusL2CloudPrice.lean) take the integer
  ρ = 82,772,439,736,412,144 with log₂ ρ ≤ 942,879,540 / 2²⁴.
  Use the exact factor Qρ/(101ρ+Q) in the pair price.
  Round log₂(ρ times the odds) down for the hit and log₂ ρ up for
  both the offset and rank debit.
* [38 trimmed trials](RadiusL2MaskPrice.lean) share the bound
  binom(590,101) ≥ 2³⁸⁵ by the factorial identity. With odds r/s
  the exact probability of fewer than two hits is
  s^(t−1)(s+tr)/(s+r)^t. Round it down in units of 10⁻¹⁶.
  Use −log₂(W/Q) rounded up for the rank debit.

[Grouping predecessor counts](RadiusL2Groups.md) makes the scores
practical to check. [The interval proof](RadiusL2BandSum.lean)
combines both sides of each threshold band and
[the region proof](RadiusL2Regions.lean) combines the 4 narrow
and 37 wide bands.

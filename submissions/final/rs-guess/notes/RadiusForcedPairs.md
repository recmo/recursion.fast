# A larger radius from forced rank increments and trimming counts

Draw n = 12,582,912 independent uniform points from a set of 2⁶⁴
distinct field elements. Except with probability at most 8,860 · 2⁻²⁸⁰,
every common table has at most 2⁷⁷ distinct polynomial tuples of degree
below k = 24,838 marking m = 74,000 agreements each, with distinct
locations on the union of marks. All these choices can follow the draws.
The marked L0 radius increases from 99.39601% to **99.41190%**.
The table model and entropy argument are from
[RadiusMoments](RadiusMoments.md).

## Skip the pairs that must increase rank

Use the order, notation and rounded prices F and P from
[RadiusSequential](RadiusSequential.md). Write L_i for the number
of raw late hits of label i, b_i = min(k,L_i), and d_i for its
number of second hits. All second hits survive trimming. Put

    A = Σ_i min(k,L_i+d_i),    B = Σ_i b_i,    s = Σ_i d_i.

The realization probability of a fixed trimmed pattern is at most

    2^[P(K−A) − F(s+B−A)].

Indeed its first min(d_i,k−b_i) pair exposures at label i must
increase rank on every surviving path. With all previous labels
fixed, the new polynomial can still vary by any polynomial vanishing
at the b_i late points and at the preceding pair exposures of label i.
Their product of linear factors has degree below k and is nonzero
at the new point. This proves independence, including when b_i = 0.
The forced counts are determined by the trimmed pattern itself since
min(k,L_i+d_i) = min(k,b_i+d_i).

Give each forced step weight one, still discarding repeated points.
Apply the previous conditional rank inequality to all other exposures.
The forced steps use A−B dimensions, leaving at most K−A rank
increments on the s+B−A other steps. The same product argument
proves the bound. The improvement in the negative log probability
is (P−F)(A−B) ≥ 0.

A is a sum of clipped counts for *one* previous hit. In the conditional
proof of RadiusMoments use D_j indicating at least one previous hit.
With i previous labels, u becomes 1−(1−y)^i and the variance term
u(1−u)y/(1−y) becomes u y(1−y)^(i−1), including its upper extension
at y = 1. This follows by the same orthogonal expansion since the
only property used there is that D_j depends on the draws at j.
Thus in the linear score the B coefficient loses P−F and the new A
coefficient is P−F. For the repeat debit, deleting a mark removes
at most one non-first hit across the slots, by promoting a second
hit if necessary. Therefore A falls by at most one, as does B.
When both coefficients are nonnegative the existing combined debit
suffices.

## Using the rank gain at 74,000 agreements

Use n = 12,582,912, k = 24,838, m = 74,000 and exactly the domain
and marked-list hypotheses of [RadiusMoments](RadiusMoments.md).
The list cap remains 2⁷⁷. The corresponding marked error fraction
is 99.41190%. Use the forced pair argument and the single trimming
chord. The extra chords discussed below are independent of this test.

Maximize the entropy objective with η = .109. The endpoint tests
still give atom mass below 2⁻²³. Since 9η ≤ 1, use the same moment
proof with the two powers bounded above by 121/40 and 299/50,
respectively. Both inequalities are checked against k/m, and the
powers at every grid ratio are rounded up using integer comparisons.

A slot now stores two quadruples, for at least two previous hits and
at least one, respectively. They use independent choices of clipping
bounds. The sign constraints in both corrected squares use the same
two-hit functions as the original tree. In the one-hit calculation,
after i steps the upward-rounded zero-hit probability exceeds its
exact value by at most i units by induction. Subtract the excess
allowance before taking the complement for an upper bound. Bound
the variance contribution by multiplying upper bounds for u_i,
y and the zero-hit probability after i−1 steps. This includes i = 1.
The coefficients on the two clipped counts are F+R_r−β and P−F.
The integer checker verifies both signs and charges the same sum
of coefficients for repeats as in the earlier proof.

### Optional quadratic improvement for trimming choices

A ninth entry of one on a slot invokes this improvement. Let
X = L/m be the late fraction, a = k/m and b(X) = min(X,a). In
addition to the original β(L−min(L,k)) bits of log multiplicity
we may credit

    1.19 m [(1−a)(X−b(X)) − (X−a)²].

Below k this is nonpositive. At and above k the bracket equals
(X−a)(1−X). The checker verifies the lower bound on log₂ binom(L,k)
for every integer L from k through m. Starting at each of k and m,
sum downward-rounded logs of the exact ratios of consecutive counts
until the two ranges meet. At m itself start with a downward-rounded
logarithm of the full binomial coefficient.

This extra term uses the same centered second moment upper bound as
the original clipping calculation. The checker verifies that the
net coefficient on b(X) stays nonnegative, so the existing clipping
minorant still applies. The bracket has slope at most 2a below a
and at most 1−a above a. Deleting a mark removes at most one late
hit, costing at most 1.19 extra bits. The repeat debit reserves two
bits within the same 160-bit total. At scale 10⁷ each centered moment
and each clipping bound used in the correction has magnitude below
2 · 10¹³, using the corrected argument bound 121 and the minimum
positive tangent parameter .03. Hence the product with m−k and
the sum over at most 899 slots after division by m fit signed
64-bit integers.

### Finite certificate

The tree covers [0,54 · .11] for E_* log₂(a/y) in 14 contiguous
intervals. There are 1,582 leaves with 8,860 trials. Of these,
5,501 use multiple mask rates and 5,947 invoke the quadratic
improvement on at least one slot. Keep the 534 trials from
[RadiusMiddle](RadiusMiddle.md) and 474 from
[RadiusIdentity](RadiusIdentity.md). With the same duplicate
allowances the failure bound is

    9,868 · 2⁻²⁸⁰ + 3 · 2⁻²⁶⁴ < 4 · 2⁻²⁶⁴.

### Byte and trial estimates

Use the same 15/11/9 draws, 20 extra positions per layer and 384
nonce bits as in RadiusMoments. The first ticket threshold becomes
143,479,884,089,438. The minimum widths stay at 234/231/233 bits.
The mandatory tail at 28.3 million trials is below 4.36 · 10⁻⁷
and the nonce exhaustion probability is below 5.60 · 10⁻²².

Each row averages two holdouts. The larger p99 is rounded up.

| Samples per seed | Windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|---:|
| 50,000 | 25 | 34,942.02 | 22.244 M | 27,252,105 |
| 50,000 | 26 | 34,932.54 | 22.943 M | 28,298,781 |
| 200,000 | 25 | 34,940.97 | 22.209 M | 27,251,432 |
| 200,000 | 26 | 34,931.09 | 22.870 M | 28,297,778 |

At 25 windows the larger holdouts save 30.32 bytes over RadiusMoments.
The remaining gap is 2,172.97 bytes. No sample reached 32 KiB.
The 26-window p99 has very little margin. The thresholds for one
fewer draw on a single layer are 66,930, 3,962 and 242 agreements.
These are selector estimates. No native timings are claimed.

Run with assertions enabled in this directory.

    python radius_spectral.py --forced
    python radius_move.py --forced
    python radius_move.py --forced --extra

## Further exploration using several chords

For integers k = h₀ < h₁ < … < h_r = m define f(l) = log₂ binom(l,k)
for l ≥ k and zero otherwise. Let λ_j be the slope of the chord
on [h_{j−1}, h_j]. These slopes are positive and decreasing because
f(l+1)−f(l) = log₂((l+1)/(l+1−k)) decreases for l ≥ k. For any raw
late count l the following piecewise linear interpolation bounds
the log count from below, with equality at the knots.

    λ_r l − λ₁ min(l,k) + Σ_{j=1}^{r−1} (λ_j−λ_{j+1}) min(l,h_j).

This vanishes below k and has the required successive slopes.
The old single chord is the case r = 1. One may round all slopes
down to the same grid before differencing, since the total expression
is a sum of slopes times nonnegative traversed lengths.

For the score use λ_r in place of β on the raw late count, and
subtract λ₁ in place of β on B. Add each new clipped sum with the
positive slope difference indicated above. Require F+R_r−λ₁ ≥ 0
where R_r here denotes the base mask log odds in RadiusPrices.
Recheck the deletion debit with these coefficients. The new
clipped sums each fall by at most one per deleted mark. For any
knot h, setting c = h/m, a lower bound for its expected clipped
fraction is

    (μ+c−√((μ−c)²+ημ(1−μ)+(1−η)η E_*[u(1−u)y/(1−y)]))/2.

Here u refers to at least two previous hits. This follows from
RadiusSpectral with the clipping point changed. The chord cμ is
also valid. The exponential bounds require changing the powers
to 9c and 9(1−c) if used at these new knots.

## What remains

At 66,930 marks a numerical search with 24 equal chord intervals
and both improvements still gave negative scores near frequency
.031 on about 78 percent of the mark mass and .00136 on the
rest. Replacing all expected clipped fractions by min(μ,c) made
the tested scores positive. That substitution is an upper bound
by Jensen and cannot certify a radius. The useful question is how
much variation can occur jointly across the two hit thresholds
and all clipping points. No new list bound is claimed from this search.

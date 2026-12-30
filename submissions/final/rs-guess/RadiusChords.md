# Two endpoint tests for a whole frequency interval

Fix a main leaf of [the finite inequalities](RadiusChecks.md#main-rows).
The aim is to prove its weighted site score positive for every frequency
0 < y ≤ 1. The key is to keep the **same interpolation weight** for
all slots, both thresholds and all trials. In particular a rising term
can cancel a falling term before we test the sign.

On [l,h] write y = (1−t)l + th. A pair (L,R) denotes the affine
function (1−t)L + tR. A lower or upper pair bounds a function throughout
the interval. Its entries need not be attainable values of that function.

## The endpoint lemma

Supply lower and upper pairs for the two binomial tails u, the one-hit
mass and the tilt, upper pairs for v, and lower pairs for each signed
constraint C. At each end evaluate the ordinary leaf sum as follows.

* Use lower entries for positive coefficients and upper entries for
  negative coefficients. In particular the price of exactly one hit
  may have either sign.
* For each slot with center z₀ ≥ 0 take

      R = max(0, u⁺−z₀−λ·C⁻, z₀−u⁻−ρ·C⁻),
      J⁺ = 2z₀u⁺−z₀² + R².

* In the three clipping estimates use u⁻, J⁺ and v⁺. In the
  second-moment estimate the coefficient of u in M is η−2a ≤ 0
  on both layers, so this gives an upper bound for M.

**Claim.** If the two resulting sums are positive, so is the entire
leaf score on this interval.

**Proof.** Each argument of the true maximum is bounded above by
the interpolation of its two upper entries, since λ,ρ ≥ 0. Hence
the maximum is at most (1−t)R₀ + tR₁. Both entries are nonnegative.
Squaring costs nothing further, since

    (1−t)R₀² + tR₁² − ((1−t)R₀+tR₁)² = t(1−t)(R₁−R₀)² ≥ 0.

Thus the pair J⁺ bounds J above. All remaining operations are affine
with known signs, including the nonnegative weights on the clipped
terms and the trials. The true score dominates the interpolation of the
two computed sums. This proves the claim even with outward rounding
at each end. In particular the two ends may select different branches
of every maximum. No breakpoints need to be found.

## Constructing the pairs

For affine pairs F,G put D = (F₁−F₀)(G₁−G₀). The only product rule is

    F(t)G(t) = (1−t)F₀G₀ + tF₁G₁ − t(1−t)D.

Subtract max(D,0)/4 from both product entries for a lower pair, or
add max(−D,0)/4 for an upper pair. This follows by (2t−1)² ≥ 0.
Multiply lower pairs only by exact nonnegative factors. Upper pairs
of nonnegative quantities can also be multiplied together.

Start with A₀ = 1 and b₀ = 0. For i ≥ 1 form

    Aᵢ = (1−y)Aᵢ₋₁,    bᵢ = y Aᵢ₋₁,
    u₁ = 1−Aᵢ,         u₂ = u₁−i bᵢ.

The exactly-one-hit mass is i bᵢ. For the variance terms use

    v₁ = u₁ bᵢ,        v₂ = u₂ bᵢ₋₁ (1+(i−1)y).

These follow by canceling 1−y in u(1−u)y/(1−y) for y < 1.
For i = 1 the second tail vanishes. At y = 1 the displayed products
are nonnegative and still bound the stipulated zero variances above.
Thus one induction supplies all slot inputs, even at the last interval.

The remaining inputs are shared by all slots.

* The frequency constraint is affine. For l > 0 use
  4p(l+h−y)/(l+h)² as a lower pair for p/y. Clearing the positive
  denominator leaves p(l+h−2y)² ≥ 0. For l = 0 use p/h.
* For the [rational tilt](RadiusRationalTilt.md) use the same
  supporting line at l for the lower bound and at y to justify
  the upper chord. Then multiply by y using the product rule.
* For l > 0 the secant of log₂(a/y) is an upper pair. Subtract
  3(h−l)²/(8lh) at both ends for a lower pair. On the first cell
  use the constant extrema of the clamped log. The [log tangent
  argument](RadiusBand.md) proves the cell and mean bounds together.

## Certificate and formalization

The [pair recurrence](radius_chords.hpp) rounds outwards at scale
10¹³, then supplies entries at scale 10⁷ to the [leaf sum](radius_slots.cpp).
The log endpoints use lower binary logarithms by repeated squaring
and negation on the reciprocal for upper bounds. The original search
uses the exponential tilt y exp(3(T′−y)). For exponent x it uses
1+s ≤ exp(s) ≤ 1/(1−s) with s = x/2³⁰, then square 30 times.
The rational replay replaces this step with a single power ratio per
coordinate. All these initial bounds are positive. Lower pairs later in the
recurrence may be negative, so signed floors and ceilings matter.

A certificate needs only a cover by successful intervals per leaf.
Bisection finds such a cover. Failed attempts can be discarded.
For Lean, prove the product rule and endpoint lemma once, induct over
the slot recurrence, then check ordered endpoints from 0 to 1. The
pairs depend only on the layer and interval, so identical intervals
can share that induction across leaves. The signs of the weighted
sums still need checking separately. [Replay counts](RadiusChecks.md#reproduction-and-scope)
separate these costs. This argument leaves the auxiliary rows, the
expectation cuts and L2 unchanged.

# The log bands need no error allowance

Let a = k/m, p = m/n, and ε = 1/Y with Y = 10¹⁰. Use the same
site function on every leaf

    L(y) = log₂(a/max(y,ε)).

Assume 4ε ≤ a. For positive y the scalar inequality ln x ≤ x−1 gives

    1−y/a ≤ L(y) ln 2 ≤ ln(a/p) + p/y − 1.

For the left inequality apply it to y/a when y ≥ ε. Below ε use
ln(a/ε) ≥ ln 4 ≥ 1. For the right inequality use p/max(y,ε) ≤ p/y.
The site law gives zero mass to y = 0. Since E y ≤ a and E(p/y) ≤ 1,
the clamped mean itself lies between zero and log₂(a/p). This needs
no estimate of the mass in a small tail. The original search debits
10 units of 10⁻⁷ on the lower band constraint. The stronger bound
allows that debit to be removed.

## One scalar inequality also controls interpolation

Write y = (1−t)l + th. For l ≥ ε let C be the chord of L through l,h.
Apply ln x ≤ x−1 to l/y and h/y, then to their reciprocals. Weight
by 1−t and t. The first pair cancels and the second gives

    0 ≤ (C−L(y)) ln 2 ≤ y ((1−t)/l + t/h) − 1
                      = t(1−t)(h−l)²/(lh).

Use ln 2 ≥ 2/3 and t(1−t) ≤ 1/4. The upper pair is the chord,
and subtracting 3(h−l)²/(8lh) from both ends gives the lower pair.
On the initial cell [0,h] use the constant extrema L(h), L(0).
These are the only cases on the integer grid.

Use the same unsigned log routine as for the clipping costs. For
positive integer inputs A,B with B ≤ 2⁶⁴ A evaluate the routine at
(2⁶⁴ A,B) and subtract 64 times the log scale. This preserves the
normalized initial mantissa. Negating the lower bound for the
reciprocal gives the upper bound.

## The other two common constraints

The frequency constraint y−a is affine. For the support constraint
p/y−1 use the tangent to p/y at the midpoint on cells with l > 0.
The interpolated bound before subtracting one is 4p(l+h−y)/(l+h)².
Clearing denominators leaves p(l+h−2y)² ≥ 0. For the first cell use
p/h. Both formulas use only downward integer division at the ends.
The support test applies for y > 0, as zero-frequency sites have
zero weight. Together with the [rational tilt](RadiusRationalTilt.md)
these bounds supply all six common pairs on a cell.

## Select one actual leaf

A single interval chain suffices. Check the first lower index is zero,
every upper index is the next lower index, and the final upper index
is 24 or 28. A fourth-power comparison gives log₂(a/p) ≤ 25/4 or
33/4 respectively. Thus some closed band contains the mean. At a
shared boundary either band suffices.

Every root compares the same tilted mean with its layer's cut. Enter
the low child when that mean is at most the cut, using the stronger
collision denominator there. Enter the other child otherwise, using
the atom bound. Keep this denominator for all subsequent splits.
Each of those compares a two-hit tail mean with a threshold. Record
the cuts in root-to-leaf order so their indices agree with the
correction vectors. This constructs a leaf on which all the signed
constraints have nonpositive mean and the trial bounds apply. No
enumeration of cases in the analytic proof is needed.

## What Lean checks

* [Band](RadiusBand.lean) and [BandRange](RadiusBandRange.lean) prove
  the two tangent estimates and both numerical ranges. A separate
  [integer price lemma](RadiusBandPrice.lean) keeps division on a
  generic natural input, so elaborating the signed rounding argument
  never needs to reduce the log recurrence.
* [BandCell](RadiusBandCell.lean) and [Site](RadiusSite.lean) prove the
  directed bounds for all positive sites in an arbitrary grid cell.
  Together with [TiltScore](RadiusTiltScore.lean) these account for
  twelve signed integers per cell. The [diagnostic](radius_tilt_kernel.py)
  compares every integer against the Python replay. These checks cover
  the common inputs. They do not include the two-hit tail columns or
  the final weighted sign.
* [BandSelect](RadiusBandSelect.lean) proves coverage for a chain of
  closed intervals. [Constraints](RadiusConstraints.lean) proves
  nonpositive mean for each signed constraint in the same order used
  by the integer score, and for a nonnegative weighted sum.
* [Select](RadiusSelect.lean.in) specializes the argument to the
  actual bands and nodes in both layers. The theorem `select`
  produces the chosen law, band, path and collision bound.
  [Protocols](RadiusProtocols.lean.in) recovers each selected trial
  from the checked catalog and proves its mean is nonpositive
  outside the trial exceptions, given the auxiliary bounds.
  The remaining `Positive` premise in `list_bound` is a strict lower
  bound on one combined mean. This permits combining coefficients
  across trials before testing the endpoints.

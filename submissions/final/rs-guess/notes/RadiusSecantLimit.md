# Exact limit of conditional exponential moments for clipping

The two tangents in [RadiusSecant](RadiusSecant.md) have an optimality
property. This identifies which information a stronger clipping argument
would need to use. It concerns a single conditional mean at a time.

Let B have at least three support points, with finite support in [0,1]
including both endpoints. In the application B is Bin(10,S)/10 for
0 < S < 1. Fix 0 < a < 1. Consider all X in [0,1] with

    E X = E B,       E exp(sX) ≤ E exp(sB) for every real s.

**Claim.** The largest E(X−a)₊ is attained by a two-point law. The
best single two-tangent bound, allowing either sign and the quadratic
limit at zero, gives this value exactly. Thus even a mixture of
arbitrarily many conditional exponential tests cannot improve the
optimized result under these assumptions. The finite grids in the
checker can still lose precision. Actual mark counts have extra
structure, including their lattice and their joint law across slots.

## The continuous family

For λ real and Δ > 0 put t = λΔ. For λ ≠ 0 set

    u = 1 − t exp(t)/(exp(t)−1),
    G(x) = [exp(λ(x−a)−u) − 1 + u − λ(x−a)] / [λ(exp(t)−1)].

The denominator is positive for both signs. The tangents at
ℓ = a+u/λ and h = ℓ+Δ are respectively zero and x−a, with ℓ < a < h.
Thus G majorizes (x−a)₊ on the real line. Reflecting x and a about
1/2 and changing the sign of λ gives the same majorant after adding
x−a, by u(−t) = u(t)+t. At λ = 0 the removable limit is

    G(x) = (x−a+Δ/2)²/(2Δ),      ℓ = a−Δ/2,   h = a+Δ/2.

The formulas are smooth there by the exponential series. For every
admissible X, E(X−a)₊ ≤ E G(X) ≤ E G(B). At zero the last step uses
the second moment inequality obtained by differentiating the moment
gap at its minimum at zero.

## The minimum is attained

Minimize E G(B) over λ and Δ. By reflection it suffices to check
escape to the boundary for λ ≥ 0. For λ > 0, G is convex. As a
function of λ(x−a) its tangent with exponential argument t gives
the right branch. For control at large λ we use the exact formula.
At x = 1 write w = λ(1−a)−u. For w large we have exp(w)−1−w ≥ exp(w)/2,
and −u ≥ t−1. Thus G(1) ≥ exp(λ(1−a)−1)/(2λ) for λ large, uniformly
in Δ. The endpoint atom makes this divergence decisive.

If λ tends to a finite positive value, t tending to zero makes
the denominator vanish with positive expected numerator. As t tends
to infinity, E G(B) tends to M/(eλ), where M = E exp(λ(B−a)).
We can beat the smallest such limiting value at finite t.
Putting q = 1/(exp(t)−1), the difference from the limit, multiplied
by λ, is

    (M/e)[(1+q) exp(tq)−1] − q[t(1+q)+λ(E B−a)].

For M/e > 1 this expression need not be negative. At a minimum
of M/(eλ) the required strict inequality instead follows when M < e.
Such a minimum exists since the expression diverges at both ends.
There λ M′/M = 1, so strict convexity of log M and M(0) = 1 imply
log M < 1. Dividing the difference by tq then gives the negative
limit M/e−1. Hence no boundary limit at t infinite is a global
infimum.

Finally suppose λ tends to zero through positive values. If t tends
to a positive value or infinity, λ E G(B) has a positive limit
by the same formulas. If t tends to zero, use
u = −t/2+O(t²) and exp(w)−1−w ≥ w²/3 for small |w|.
The expected squared argument is at least λ² Var B, and when
t/λ tends to infinity it is asymptotic to t²/4. The denominator
is asymptotic to λt. Thus Δ can tend neither to zero nor to infinity
on a minimizing sequence. For λ exactly zero this also follows from
the quadratic formula. Passing to subsequences proves attainment.

## The contact points realize the bound

At a minimizing pair take the signed law V supported on ℓ,h with
total mass one and mean E B. Hold V fixed in the following derivatives.
At either contact, both parameter derivatives of G vanish because
the majorant touches the same fixed function there. Consequently
the expectations under B and V of each derivative agree, both zero.

For λ ≠ 0 write G(x) = A exp(λx) plus an affine function. We have

    ∂ log A / ∂Δ = −λ t exp(t)/(exp(t)−1)² ≠ 0.

The Δ derivative therefore gives equality of the exponential moments
at λ. The λ derivative then gives equality of their first derivatives
there. The weights of V are strictly positive. Otherwise its mean
is outside or at the boundary of [ℓ,h], and linear extrapolation of
the strictly convex exponential gives E exp(λV) ≤ exp(λ E B),
contradicting strict Jensen for B.

At λ = 0 the Δ derivative gives E(B−a)² = Δ²/4. This puts E B strictly
between the contacts since Var B > 0, and gives equality of second
moments. The λ derivative is a cubic in x with leading coefficient
1/(6Δ), by expanding G. So the third moments match as well.

Write f(s) = E exp(sB) − E exp(sV). It has at least four real zeros
counted with multiplicity, two each at 0 and λ, or four at 0.
Each operator D−c, where D differentiates in s, loses at most one
zero by Rolle's theorem applied to exp(−cs)f(s). If ℓ ≤ 0, applying
(D−ℓ)(D−h)² gives the strictly positive function

    E [(B−ℓ)(B−h)² exp(sB)],

which is impossible. Similarly (D−h)(D−ℓ)² rules out h ≥ 1.
Applying (D−ℓ)²(D−h)² gives a strictly positive function, so there
are exactly four zeros counting multiplicity. Since both contacts
are interior and B has endpoint atoms, f is positive at both tails.
All zeros have even multiplicity, hence f ≥ 0 everywhere.

This makes V admissible. Its expected majorant equals that of B by
the matched moments, and it has no loss at either contact. This
proves the claim.

## A strict gain from two nested sets

Take a = 24,838/63,500. Condition on a common predecessor history,
and evaluate the same fresh label against two nested sets. For example
the first set can be the sites hit at least twice by an early prefix,
and the second set those hit at least twice by a longer prefix.
Reusing a fresh label for these expectations is valid for iid samples
before the repeat repair. Let X ≤ Y be its fractions of marks in
the sets. Consider conditional site masses s = .36 and t = .40.

Applying all exponential moment constraints to each marginal
separately cannot prove a lower bound above **.616611** for
E[min(X,a)+min(Y,a)]. Indeed, consider the two-point laws with
means s,t on the respective supports {.227,.533} and {.242,.551}.
For either law V with mean p and any real λ, put z = exp(λ/1000).
The polynomial

    (1−p+p z¹⁰⁰)¹⁰ − E z^(1000 V)

is nonnegative for z > 0. The [integer check](../radius_nested.py)
clears denominators and substitutes z = 1+x for x ≥ 0, doing the
same to the reversed polynomial to cover z ≤ 1. The constant and
linear terms vanish. Divide by x² and drop the nonnegative terms
from original degrees above ten. The remaining polynomial is
nonnegative by interval bounds in steps of 10⁻⁵ up to .01, and
has nonnegative coefficients after translating by .01.
The two laws thus pass every marginal test and their expected
clipped sum is .61661027 to eight decimal places.

Now put Z = X+Y−2a, D = Y−X, b = .157. Pointwise,

    |X−a|+|Y−a| = max(|Z|,D) ≤ b + Z²/(4b) + (D−b)₊.

Apply the spectral variance estimate to the **sum** of the two site
indicators. Their covariance is s(1−t) by nesting, so

    E Z² ≤ (s+t−2a)² + [s(1−s)+t(1−t)+2s(1−t)]/10.

D is itself a fraction of marks in a site set of mass t−s.
Apply the two-tangent formula to (D−b)₊ with λ = 13 and tangent
argument gap 5/2. Subtract the resulting absolute-value bound
from s+t+2a and halve. Running `python radius_nested.py` verifies
a lower bound **above .617637**, a strict gain exceeding .001.
This example uses the additional information about the sum and
difference of the indicators. It does not assert that either
extremal marginal law occurs in a polynomial list. [RadiusBridge](RadiusBridge.md)
integrates the joint bound over varying conditional masses in a
384-slot trial.

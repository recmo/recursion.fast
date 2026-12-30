# A posterior bound using two moments of the site frequencies

Use the L0 model, entropy maximizer, vector normalization and notation
of [RadiusPosterior](RadiusPosterior.md), with m = 67,322, η = 1/9,
a = 24,838/m and p = m/12,582,912. Write E for the star average over
sites in formulas involving only site variables. Zero frequencies have
zero mass. Set M = E y.

Suppose

    .0245 ≤ M ≤ .0258,       E y(y−.031)² ≤ .00000045.           (1)

For slots with 22 through 60 previous iid labels, the total lower bound
on expected retained late hits improves by **at least 1,213 hits** over
the original square-root estimate. Use the better bound in each slot.
The comparison precedes the repair for repeated sampled labels and any
optimization against the exponential bounds. There are no restrictions
on individual site frequencies. The conditions concern the maximizing
law, which may differ from the uniform law on the list. This does not
prove that every oversized list satisfies (1).

## Center the nine-observation inequality

Keep the weighted observations O, Z, t_j, λ_j and ε = 2⁻⁷⁷ p⁻⁹ from
RadiusPosterior equation (3). There is a centered version for any B,

    (E ⟨F_j,B_j⟩)² ≤ [a−M+(1−a)ε] ·
        [E λ_j ‖B_j‖² + (64/81) ‖E B‖²].                       (2)

In the same weighted Cauchy-Schwarz argument replace X by X−y.
Given O, write e and f for the first and second posterior moments of Z.
Since ⟨X,y⟩ = Z, expanding the squared conditional mean gives

    ‖E[Z(X−y)|O]‖² / f = ‖E[ZX|O]‖² / f − 2e + M e²/f.

The last terms average to at most −M by e² ≤ f and E Z = M.
The first term averages to at most a+(1−a)ε as before. This
cancellation works for arbitrary site frequencies.

## Replace the conditional frequencies by a scalar threshold

Put T = .0265, c = 5.3, R = .16, and define

    L(y) = T/(9y)+8/81,     v(y) = min(c,1/L(y)),
    b(y) = 2v(y)−L(y)v(y)²,      J = 9/(4T·(8/81)).

Thus b is increasing (maximize 2v−Lv² on [0,c]) and v²/y ≤ J
by AM-GM. With B_j = v(y_j) F_j use 2√(xy) ≤ x+y in (2). Moving
the diagonal term to the left gives

    E b(y_j) ‖F_j‖² ≤ a−M+(1−a)ε + (64/81) ‖E B‖²
                         + (J/9) E (t_j−T)₊ ‖F_j‖².           (3)

Here are bounds for each remaining term.

* Put l = .0245, h = .0258, z = .000043. The identity
  E(1/y) ≤ 1/p follows by counting sites. Cauchy-Schwarz on
  √y and √y (y−.031+z/y) gives

      Var y ≤ l(.031−l)−z + √[h(.00000045+2z(h−.031)+z²/p)]
            ≤ V = .000212.

  We used that M(.031−M) decreases on this interval.
* Set d_j = E[E_U v | X_j=1]−E v, where E_U averages marks on
  label U. The two derivative bounds of RadiusSpectral give
  E d² ≤ η² Var v ≤ c²/(4·81), by applying the second derivative
  test to the centered E_U v. The coordinates of E B are y_j d_j.
  Since |d_j| ≤ c,

      ‖E B‖² = E y d² ≤ c² [R/(4·81)+V/(4(R−h))].

  This uses (y−R)₊ ≤ (y−M)²/(4(R−M)).
* Similarly E t = M and Var t ≤ V/81 by taking y in place of v.
  Hence E(t−T)₊ ≤ (√[(T−h)²+V/81]−(T−h))/2 ≤ .000532.
  By the atom test Z ≤ (k−1)/m+2⁻²¹ ≤ a, so t ≤ a.
* Given a marked site j, the maximum conditional atom is at most
  2⁻²¹/y_j. Pair overlap for two independent conditional labels gives

      ‖F_j‖² ≤ a+M−2t_j+ρ_j,   ρ_j = (1−a)2⁻²¹/y_j,
      E ρ ≤ ρ₀ = (1−a)2⁻²¹/p.

  Thus on t_j > T the bound is at most a−l+ρ_j. The last expectation
  in (3) is at most (a−l)·.000532+aρ₀. This accounts for rare sites
  even when the conditional collision probability is large.

Call the resulting upper bound in (3) A, using l in place of M
in a−M. The checker gets A < .384817.

## A pointwise inequality for the sum of variance gains

For slot i let u = 1−(1−y)^(i−1)(1+(i−1)y) and q_i = u(1−u)/(1−y),
extended by zero at y=1. Here q_i ≤ 1. For y ≤ 1/2 use u(1−u) ≤ 1/4,
and otherwise use i/2^(i−2) as an upper bound. Put

    s_i = 1.01 q_i(.032)/b(.032).

The covariance contraction in RadiusPosterior is at most E q_i ‖F_j‖².
By (3) it is at most s_i A + .395 E(q_i−s_i b)₊ + ρ₀ since
a+M < .395. Subtracting the resulting variance bound from V_old
gives a reduction of at least

    E [(9−10y)q_i/81 − .395(q_i−s_i b)₊] − s_i A − ρ₀.

Indeed the available variance before the contraction is
η(E u(1−u)−W), with W = η E y q_i. Sum the bracket over i = 22,…,60.
On all of (0,1] the resulting function is at least

    .256 + 21.27 y − 126000 y(y−.031)² − .034·.00535/y.         (4)

Run `python radius_profile.py` to verify (4). The checker bisects
[0,1] and proves the inequality on 288 closed intervals, ignoring
the undefined endpoint 0 on the right. It bounds q_i as the product
of three nonnegative monotone factors u, (1−y)^(i−2) and 1+(i−1)y.
For each of the two affine forms in q_i it uses the lower slope
at the right endpoint and then the appropriate endpoint of the
q_i enclosure. The positive term .395 s_i b uses lower endpoints.
All comparisons use integers or rationals, with scale 10¹² for
the directed rounding. On the right of (4) the squared distance
is bounded below by the squared distance from .031 to the interval.

Taking expectations in (4), using (1) and .00535 E(1/y) ≤ 1,
then subtracting A Σ s_i + 39ρ₀ gives a total reduction above .032436.
Discarding negative gains only helps. Finally μ = E u ≤ iM/2 ≤ 30h
by counting hits, and W ≤ h/9. Thus √[(μ−a)²+V_old] ≤ .45.
Rationalizing the square-root clipping estimate gives the stated
gain by multiplying the summed positive reductions by m/(4·.45).

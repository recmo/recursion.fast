# A repeat bound for power ten at 67,322 agreements

Use n = 12,582,912, k = 24,838, m = 67,322 and p = m/n, with the
uniform random domain and distinct locations of
[RadiusHinge](RadiusHinge.md). Suppose more than 2⁷⁷ distinct
polynomial tuples each mark m agreements with a common table.
At **any** entropy maximizer w with η = 1/10, let y be a site's
marking probability, E the site average with masses y/m, and E_U
the average over the m marks of label U. Outside probability
3 · 2⁻²⁸⁰ the following two bounds hold.

    E [y exp(3(.369−y))] < .27
    Σ_U w_U² < 1 / 1,410,000.

Thus in an iid sample of t labels the expected number of repeats
after the first occurrence of each label is at most
binom(t,2)/1,410,000. The basic atom bound at this η gives only
binom(t,2)/61,000. This result allows the tenth-power clipping
estimate with a smaller repeat cost. It leaves the unrestricted
list size at 67,322 agreements open.

## A tilted estimate for repeated labels

Maximize F(w) = E ln y + H(w)/10 over the full simplex. Comparison
with uniform weights gives F ≥ ln p + (77/10) ln 2. At every
positive label stationarity gives

    F = E_U ln y − (ln w_U)/10.

Write a = k/m. By root counting E_U y ≤ a+(1−a)w_U.
The function ln(a+(1−a)x)−(ln x)/10 has maximum at an endpoint
on [1/61,000,1], since its derivative has the sign of
9(1−a)x−a. At 1 it vanishes. At the lower endpoint replace the
log argument by .369 since a+1/61,000 < .369. Both values are
strictly below the uniform comparison by integer tests. Thus all
atoms are smaller than 1/61,000 and E_U y < .369.

For any λ ≥ 0 let z(y) = y exp(λ(.369−y)). For each positive
label E_U ln z ≥ E_U ln y. Stationarity gives

    w_U ≤ 2⁻⁷⁷ p⁻¹⁰ exp(10 E_U ln z).

Now average under w. The entropy contraction from
[RadiusMoments](RadiusMoments.md) applies with power 10 to the
site vector 10 ln z. It gives

    Σ_U w_U² ≤ 2⁻⁷⁷ (E z / p)¹⁰.

In particular it suffices to prove the first displayed test with
λ = 3. The tilt suppresses frequencies near one while retaining
the stationarity inequality for every label.

## Three small trials

Assume E z ≥ .27 and write C = .27−z. Use
[these three trials](../radius_tilt.json) of sizes 11, 12 and 12.
The argument is [RadiusForcedPairs](RadiusForcedPairs.md) with
one rate per trial, the original chord β = log₂ binom(m,k)/(m−k)
rounded down, and no curvature credit. No auxiliary shortening
events are needed. Weaken the bound by eight bits per slot.
The deletion price is at most 160 as checked directly. Use
1/61,000 for the repeat deduction throughout this proof, avoiding
any reliance on its conclusion.

Apply the positive-part correction of RadiusHinge to C, with
power 10 and upper exponents 3.69 and 6.32 for 10a and 10(1−a).
The conditional quadratics use the same pairs of slopes and
curvatures as before and freshly checked intercepts. Outside the
three trial exceptions the normalized scores all have nonpositive
expectations. Add the weighted constraints p/y−1 and C. The sum
is strictly positive at every site frequency, a contradiction.

Run `python radius_tilt.py` with NumPy and assertions. The checker
covers (0,1] with 812 intervals. It uses the same slot encoding
and directed price conventions as RadiusHinge. For [l,h] use
z ≤ h exp(3(.369−l)). To bound exp(x) from above begin with
1/(1−x/2³⁰) and square 30 times, rounding upward throughout.
This works for either sign of x by ln(1−u) ≤ −u for u < 1.

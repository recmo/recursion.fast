# Certifying shortening with two endpoints per interval

The [shortening proof](Radius.md#2-one-shortening-inequality) needs
one line below the available credits. A witness supplies a sequence
of intervals from 0 to m−k. The ordinary mask covers the first one.
Every later interval uses one row already valid at its left endpoint.
The checker never evaluates the shortening formula outside its domain.

## Integer test

Write U = 2²⁴, t = Uθ and B = Uβ. Verify 0 ≤ t ≤ U and
15U + 49t ≤ U log₂(Q/W). This leaves a nonnegative coefficient
on every extra rank. Require 0 < B ≤ the group's scaled cap.
Use the [directed log check](RadiusPrices.md) to certify integer
lower bounds on these quantities at x.

    a ≤ U log₂ binom(k+x,k)
    b ≤ U log₂ binom(k+x,k−j)
    p ≤ U (64 + log₂(k/h))
    q ≤ U (64 + log₂((k−j)/h))
    z ≤ U (64 − R)

Here h = k−θj and 0 < j < k, so Uh = Uk−tj is strictly positive.
The group already supplies z as its inverse odds price. If the
auxiliary list has at most 2^s elements, check

    (U−t)(a+kp) + t(b+jz+(k−j)q) + DU²
      ≥ UBx + (U−t)555U + tsU + 64kU².

The three biases contribute exactly 64kU² since
(U−t)k + tj + t(k−j) = Uk. Cancelling and dividing by U² gives
the desired endpoint inequality. For the ordinary interval only
a + DU ≥ Bx is needed at its right endpoint. Use concavity of the
**exact** credits between endpoints. Rounding the price at each
integer independently need not preserve concavity.

## Witness construction

The [generator](radius_shortening.py) keeps the existing slopes for
comparison. Working backwards from m−k, stop when the ordinary
bound reaches the current endpoint. Otherwise pick the first row
in increasing gap order that passes at its gap and the current
endpoint, then move to that gap. The generator fails if it cannot
find one. Neither optimality nor completeness of this search enters
the proof.

| Layer | Groups | Distinct interval sequences | Sequences including tilt | Intervals checked | Longest sequence |
|---|---:|---:|---:|---:|---:|
| L0 | 5,827 | 93 | 1,412 | 32,084 | 15 |
| L1 | 5,866 | 21 | 667 | 26,411 | 9 |

The sequences include the ordinary interval. The 58,495 intervals
replace a partition at every auxiliary gap for each group. They
are internal to the 592 main trials. The agreement, trial count
and modeled transcript size are unchanged.

[RadiusShorten.lean](RadiusShorten.lean) proves that the blocked
factorial product equals the ordinary product, the consecutive ratio
inequality after clearing denominators, the endpoint principle for
positive rational sequences and coverage given two local interval lemmas.
The [trial modules](RadiusPipeline.md) check all the numerical
premises by kernel reduction. Products of 256 consecutive factors
share the prefix work across different binomial coefficients.

The checker folds each route once, passing the result for the
previous interval directly to its successor. The group count and
mass checks do not inspect the correction lists. Their bounds
follow for any [slot word](RadiusSlotWord.lean) by construction,
as shown in the [packed sign proof](RadiusBatch.md#compute-the-residuals-over-naturals).

For a direct application of the endpoint principle, take the
positive rational sequence

    f(x) = C · binom(k+x,k)^(U−t) · binom(k+x,k−j)^t / 2^(Bx),

where for an auxiliary interval

    C = 2^(DU) (k/h)^(k(U−t)) ((k−j)/h)^((k−j)t)
        / (2^(555(U−t)+st) o^(jt)).

The goal is f(x) ≥ 1. The endpoint test proves f(x)^U ≥ 1
by multiplying the directed price inequalities, hence f(x) ≥ 1.
The ratio f(x+1)/f(x) is the product of the two decreasing
binomial ratios to nonnegative powers, divided by 2^B. For ordinary
intervals set t = 0 and C = 2^(DU). The Lean lemma compares f with 1 by cross multiplication.
No real logarithm library is required.

[RadiusCredit.lean](RadiusCredit.lean) proves this argument for
factorial ratios. Products and natural powers preserve the decreasing
ratio property. The directed price bounds multiply to prove both
endpoints, then the interval lemma fills the interior. Finally
[RadiusUnbias.lean](RadiusUnbias.lean) cancels the 64-bit shifts.
In the generated modules, `all_good` proves that every group of
every trial has an ordinary credit or an eligible row satisfying
the exact product inequality at every integer x from 0 to m−k.

## Dyadic weights

Write o = r/d and H = Uk−tj. The two normalization factors
1+ok/h and 1+o(k−j)/h have denominator dH and numerators

    a = dH + rkU,    b = dH + r(k−j)U.

Their weighted sum satisfies (U−t)a + tb = U(d+r)H. It therefore
suffices to prove U^U a^u b^v ≤ (ua+vb)^U for u+v = U = 2^n.

For U = 1 this is equality. For U = 2m divide the weights into
two pairs totaling m each by putting min(u,m) copies of a in the
first half. Let A and B be the sums of the two halves. Multiplying
the inductive bounds gives m^(2m) a^u b^v ≤ (AB)^m. Now multiply
by 4^m and use 4AB ≤ (A+B)². This gives the claim without any
enumeration of tilts. [RadiusTilt.lean](RadiusTilt.lean) proves the
general inequality and its specialization to these numerators.

## From counts to the better branch

[RadiusCounts.lean](RadiusCounts.lean) interprets the factorial ratios
as cardinalities of fixed-size subsets of H. For L = k+x set
a = k/h, b = (k−j)/h, o = r/d and q = Q/W. Define

    A = binom(L,k) a^k,        B = binom(L,k−j) o^(−j) b^(k−j),
    Z = 1+o,                   Y = 1+oa,                  V = 1+ob.

Write the two earned factors relative to the reference mask
o^k/Z^M, including the reward for Δ extra ranks, as

    E = A q^Δ Z^M / (2^555 2^(15Δ) Y^M),
    S = B q^Δ Z^M / (2^s   2^(64Δ) V^M).

The shortening factor excludes the separate accidental-match fee.
Raise the first identity to U−t and the second to t, then multiply.
The normalization inequality gives Y^(U−t) V^t ≤ Z^U. The rank
price gives 2^(15U+49t) ≤ q^U. Cancelling leaves

    A^(U−t) B^t ≤ max(E,S)^U · 2^(555(U−t)+st).

The certified product bound therefore implies
2^(βUx) ≤ max(E,S)^U · 2^(DU), where β is the actual slope in bits.
This proof uses no fractional powers. The ordinary alternative gives
the same statement with binom(L,k) in place of max(E,S).

[RadiusMasks.lean](RadiusMasks.lean) proves that multiplying each
earned factor by the reference mass recovers the corresponding
Bernoulli mass summed over the subsets, with the branch charge and
rank reward included. The only odds cancellation needed is
o^(−j)o^k = o^(k−j). The theorem `branch_sum` takes a lower bound
per retained subset in each branch. It allows different path masses
for different subsets and compares the two sums only after summing.

## Counting paths

The experiment only needs a polynomial list at the original degree.
Shortening is now a proof of the list bound. It takes place outside
the experiment. [RadiusDivide.lean](RadiusDivide.lean) removes one
chosen location at a time, using quotient and remainder by a monic
linear polynomial. Removing all k locations also proves uniqueness.

Let W be the prior assignment space with the new polynomial included,
A the old space and V the common kernel of the hit equations in W.
Write Δ = dim A − dim V. The k-site uniqueness lemma makes projection
injective on every solution space containing at least k constraints
at distinct locations. Thus dim V ≤ dim A.

* [RadiusBasis.lean](RadiusBasis.lean) adds one equation from H
  whenever the current kernel strictly contains V. Starting with k
  sites gives dimension at most dim A. Each strict inclusion reduces
  dimension, so at most Δ additions suffice. The probability of
  selecting exactly this subset pays at most 15Δ+555 bits.
* [RadiusPaths.lean](RadiusPaths.lean) removes the union of the
  accidental kernels from V. For a nonzero functional f, adding a
  scalar multiple of one vector outside its kernel injects
  ker f × F into V. At most |E|·|V|/Q assignments are removed,
  where E is the set of eligible sites. A clean assignment has no
  extra matches except those forced by V. Each clean assignment
  selects a different pair in A × Fin(2^s). The slot map depends
  only on the candidate list. Vacancies and overfull lists abort.
* [RadiusBranch.lean](RadiusBranch.lean) sums the retained
  probabilities over the two families of masks. For the first
  family let L be the total probability of completing the equations
  with the required kernel. For the second let R be the probability
  of selecting a pair giving that kernel. Both totals include mask
  probabilities. With Δ extra ranks and reference mass m₀ it proves

      max(EarnedBasis, EarnedShort) · m₀ ≤ max(L, 2R) q^Δ.

  Here the earned factors are E and S of the preceding section.
  The factor 2 accounts for accidental matches exactly once.
  Each option receives 1/64 of the experiment, so their combined
  contribution is at least max(L,2R) q^Δ / 128.

[RadiusPolynomial.lean](RadiusPolynomial.lean) builds the candidate
list from the image of the new polynomial map, filters by the chosen
sites and the total agreement threshold, and applies the preceding
lemmas. [RadiusMixture.lean](RadiusMixture.lean) adds the ordinary
mask and the two options per auxiliary row with fixed weights.
With at most 20 rows, a six-bit draw suffices. Vacant choices abort.
[RadiusBudget.lean](RadiusBudget.lean) checks that the retained
probabilities before the rank reward sum to at most one. It uses
the expansion of a product of sums over the subsets of eligible
sites, both for the first mask and the completion step.

Let M be the mixture of the retained masses after multiplying the
two full-rank branches of each row by q^Δ. The generated `all_path`
theorems prove, for every main group and every x from 0 to m−k,

    2^(βUx) m₀^U ≤ (128 M)^U 2^(DU).

Here m₀ is the reference probability for k late hits. The factor
128 costs seven bits per paid slot in the coarse score.
The bound assumes the auxiliary list bounds and an evaluation model
in which old assignment and new polynomial jointly determine a
vector and each match is a linear equation. It does not construct
the full random experiment or prove its global failure probability.

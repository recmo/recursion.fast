# A larger unrestricted decoding radius on L1

Draw n = 5,242,880 locations independently and uniformly from 2⁶⁴
distinct field elements. Except with probability at most 2,100 · 2⁻²⁸⁰,
every common table has at most **2¹⁰¹** distinct polynomial tuples of
degree below k = 1,556 marking m = **5,450** agreements each. Require
distinct evaluation points on the union of the marks. As in the
[sequential interpolation proof](Radius.md), tuples over an extension
are allowed and the entire witness can depend on the draws.

The [padded bound](RadiusTransfer.md) uses 5,600 marks at 77 bits.
The new marked radius is 99.89605%, up from 99.89319%. The extra
24 list bits fit in [one additional initial BEEP sample](RadiusBEEP.md).
There are no restrictions on derivatives or on intersections between
mark sets. The separate repeat allowance remains 20 positions.

## Spending the list bits

Use [the polynomial maximizer](Radius.md#4-choose-the-law-once)
with p = m/n, a = k/m, η = 1/10 and N = 1,000,000. The two
endpoints of the convex atom bound are covered by

    n¹⁰ < 2¹⁰¹ m¹⁰,
    k/m + 1/N < .286,    N (.286n)¹⁰ < 2¹⁰¹ m¹⁰.

Thus the collision probability is at most 1/N throughout the proof.
Since N > m, the expected site frequency under the mark law is at
most a. The variance lemma applies with coefficient .10 in place
of .142, and the conditional exponential moment argument allows
power ten. We can still use the existing split
at E z₀ = .18 for z₀ = y exp(3(.278−y)). For each supported label
Eᵤ y < .286, so take z = exp(.024) z₀ in the
[collision inequality](Radius.md#one-inequality-for-variance-and-collisions).
When E z₀ ≤ .18 we have E z ≤ .18/(1−.024) < .185, giving

    δ ≤ 2⁻¹⁰¹ (E z / p)¹⁰ < 1/50,000,000.

Above the cut use 1/N. The change of scale lets us keep the old
tree even though .278 is smaller than k/m.

## Interpolation and finite checks

Use [the same record and score](Radius.md#3-from-distinct-samples-to-independent-samples).
Charge eight bits per slot for the mixture and accidental matches.
The additional t log₂(nt+1) debit in the older certificate was a
weakening after multiplying the record probabilities. Omit it here.
Retain the full deletion charge C m binom(t,2)/N and the 280-bit
reserve in every trial.

Run `python radius_slots.py --middle` with assertions enabled.
The following data specify the specialization of [the interval proof](Radius.md#6-the-finite-inequalities).

* Recheck the first eight [auxiliary rows](radius_rungs.json) at
  the new n. Their cap exponents in order are 807, 779, 756, 739,
  724, 712, 700 and 690. The next gap 4,100 exceeds m−k = 3,894.
* Use the [quadratic coefficients](radius_cclose.json) with the
  [intercepts for 5450](radius_intercepts.json). Bound the two
  exponents 10a and 10(1−a) from above by 2.856 and 7.145. The
  checker uses chords of concave functions with rational endpoint
  enclosures and three Bernstein coefficients per interval.
* Reuse the [L1 tree and trial parameters](radius_rungs.jsonl.gz).
  The 28 bands of width .30 cover log₂(a/p). The split at mean
  y exp(3(.278−y)) equal to .18 is just a partition of the site
  laws. The constant .278 need not bound a here. Use the stronger
  collision estimate on the low child only.
* Read one [weight vector](radius_middle.json) per leaf in left-first
  order. Its first four entries price the two site and two band
  inequalities, followed by one entry per cut along the path and one
  per trial in file order. Omit zero-weight trials. Positivity on
  every interval is checked with integer bounds. The choice of
  weights requires no optimality claim.

A violating list therefore forces one of 614 auxiliary or 1,486
main trials above its counting threshold. The replay visits 574,860
intervals across 318 leaves. The union bound gives
the stated exception. The stronger cap uses the same tilted
collision inequality as the 5,600-mark proof.

## Cost on the three layers

Run `python radius_budget.py --middle` to combine this row with
[66,160 marks on L0](RadiusTransfer.md) and [497 on L2](RadiusShorten.md).
For comparison keep the older, looser exponents 95/107/134 with one
extra initial sample per layer.
The L1 seed price is 54 and the four cut prices are 9, 21, 51, 121.

| Draws | Mean mandatory trials | Probability above 28.3 million |
|---|---:|---:|
| 13/10/8 | 1,798,144,155 | 99.9981% |
| 14/11/9 | 2,984,353 | 0.000091% |

At 11 draws, the L1 ticket alone falls from about 789,603 to
586,368 expected trials. This still leaves the ten-draw L1 ticket
at 562 million. The target of 3,180 marks remains open.

With 14/11/9 draws the selector averages **34,594.62 bytes** over
two 200,000-stream holdouts (seeds 917243 and 648137). Neither had
a proof under 32 KiB. The [5,600-mark plan](RadiusShorten.md#effect-on-the-draw-budget)
saves about 53 bytes on average. These are size and search estimates.
Verifier and secure-step times have not been measured for this plan.

### How far each layer is from removing one draw

Hold the other two layers at their proven marks and draw counts
in the 14/11/9 plan. Reduce one draw and require the probability
of exceeding 28.3 million mandatory trials to be at most 1%.
The checker evaluates both sides of each boundary with the
[directed geometric tail](radius_tail.py). Higher mark counts
decrease the ticket threshold, so the risk is monotone.

| Layer | Draws tested | Proven marks | Last passing m | Risk at m | Risk at m+1 |
|---|---|---:|---:|---:|---:|
| L0 | 13/11/9 | 66,160 | 47,890 | .9991% | 1.0003% |
| L1 | 14/10/9 | 5,450 | 3,425 | .9946% | 1.0077% |
| L2 | 14/11/8 | 497 | 255 | .9755% | 1.1099% |

These thresholds apply separately. For simultaneous reductions
the layers share a single work budget, motivating the smaller
45,000 / 3,180 / 230 targets.

## Moving one block from L2 to L1

On 41 blocks of 2¹⁷ sites the bound becomes **5,535 marks at 122 bits**,
a marked radius of 99.89700%. Apply the
[restriction lemma and tangent](RadiusTransfer.md#transfer-lemma)
to the 40-block result. Use overlap h = 1,555, tangent point 1,536
and ratio 1,503/1,000. Run `python radius_transfer.py` to check
2⁻¹⁹ < p < 2⁻¹⁸ and the second-moment multiplier below 265 with
τ = 2⁻²¹. Thus the exception is below 556,500 · 2⁻²⁸⁰.
The old 107-bit source would require p > 2⁻¹⁵ at this cap.

Run `python radius_budget.py --shift` for 102/41/19 blocks with
66,160/5,535/510 marks, 95/122/76 list bits and 1/1/0 added samples.
The L1 seed costs 9,937 and the cuts cost 26,924 / 16,922 / 10,633 /
6,678. This keeps 71,565,309 commitment permutations. The mandatory
search averages 2.920 million trials with upper tail below 8.77 · 10⁻⁷
at 28.3 million. With 14/11/9 draws the same holdout seeds give
34,549.33 and 34,548.23 bytes. None of the 400,000 modeled proofs
fell below 32 KiB. No native timing claim follows from these estimates.

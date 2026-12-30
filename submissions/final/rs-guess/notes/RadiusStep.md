# Slot-dependent priors for the auxiliary lists

On the [RadiusMesh](RadiusMesh.md) random domain, the following seven
bounds hold simultaneously outside probability **5,319 · 2⁻²⁸⁰**.
At degree below j each common table admits at most 2^b distinct
polynomial tuples marking j+g agreements apiece. As usual the union
of marks has distinct evaluation points.

| g | j | b | Trials |
|---:|---:|---:|---:|
| 18,000 | 9,450 | 1,801 | 284 |
| 22,000 | 12,100 | 1,736 | 239 |
| 27,500 | 16,500 | 1,667 | 225 |
| 31,000 | 19,500 | 1,630 | 262 |
| 33,000 | 21,200 | 1,610 | 250 |
| 35,000 | 22,900 | 1,591 | 249 |
| 37,000 | 24,500 | 1,572 | 238 |

Each proof uses only the 56 previous auxiliary bounds, totaling
3,572 trials. This leaves 63 choices for the main proof. They fit
the same eight-bit debit by giving each branch in a pair mass 1/128
and ordinary sampling mass 1/64.

## A clipping estimate at each slot

Write k = j for the current row, m = k+g, a = k/m and p = m/n.
Maximize the entropy objective with L = 240 and N = 2⁴⁸ as in
[RadiusDual](RadiusDual.md). The same endpoint test gives the
variance bound and E y ≤ a, E(p/y) ≤ 1 under the site law.

Allow a different first-pair probability and late-hit rate in
each slot. Use the same score, deletion bound and sequential debit
as [RadiusMesh](RadiusMesh.md). With this freedom the clipped
counts need different coefficients in different slots. We bound
each expectation separately.

Let h_i and u_i be the binomial tails for at least two hits and
at least one hit among i predecessors at a site of frequency y.
Write X for the fraction of marks on the next label with the
corresponding number of predecessors. Its mean μ is E h_i or E u_i.
Use the variance bound V_i of RadiusDual and write

    J_i(x) = (x − √(x² + V_i))/2.

For either threshold Cauchy–Schwarz gives both equivalent bounds

    E min(X,a) ≥ μ + J_i(a−μ) = a + J_i(μ−a).

Take a crossing E h_c ≤ a ≤ E h_d. Monotonicity and concavity
of J_i give these lower bounds for the expected clipped fractions.

* For B and i ≤ c, use E [h_i + J_i(h_c − h_i)].
* For B and i > c, use E [a + J_i(h_i − h_d)].
* For A at every i, use E [a + J_i(u_i − h_d)].

Negative arguments are allowed, including for c < i < d. This
avoids any restriction on trial lengths relative to the crossing.

## Directed check

Run `python radius_step.py` with assertions enabled and GCC. The
[driver](../radius_step.py) reads the [rows](../radius_step.json.gz),
checks the shared auxiliary bounds and prices each trial. The
[interval kernel](../radius_step.cpp) evaluates all individual
predecessor counts. The floating square root supplies a starting
integer only. The kernel increments it until its square reaches
the integer radicand. The sign of each pair price selects the
appropriate endpoint bound on the pair probability.

Begin at c = 2 since E h₂ = E y² ≤ E y ≤ a. Each row gives the next
d, the four multipliers of [RadiusLift](RadiusLift.md) and a mixture
of trials. Each trial is divided by (t−1)k. All multipliers and
weights are nonnegative. The terminal row d = 0 excludes E h_c ≤ a
without trials or a lower bound on E h_d. Thus the strict positivity
checks exclude every law. The seven rows use 1,747 trials and
230,392 frequency intervals.

For example, at main dimension 24,838, target 63,000, W = 2,
rate .002 and loss 14,000 the selected-row slope increases from
5.8827 to 6.0817 bits per excess hit, rounded down. The main proof
at 63,000 remains independent of these seven extra rows.

## Main bound at 62,500 agreements

With n = 12,582,912 and k = 24,838 on this domain, outside probability
**9,243 · 2⁻²⁸⁰** every table admits at most **2⁷⁷** distinct
polynomial tuples of degree below k marking m = 62,500 agreements
each. The table and marked tuples can depend on the draws.
The marked radius is **99.50329%**. The protocol keeps the separate
allowance of 20 repeated positions.

Use the main experiment of RadiusMesh with all 63 shortening rows,
the branch probabilities above and the same maximum of 3,200 slots.
For the entropy maximizer at η = 1/10 the atom bound is now 1/13,000.
Indeed with p = m/n and a = k/m,

    2⁷⁷ p¹⁰ > max(1, 13000 · .398¹⁰),   a + 1/13000 < .398.

Use z = y exp(3(.398−y)). The three trials of RadiusSecant with
the new parameters exclude E z ≥ .32. Use upper bounds 3.98 and
6.03 on 10a and 10(1−a) in the two-tangent calculation. By
[RadiusTilt](RadiusTilt.md), the repeat probability is at most
2⁻⁷⁷ (E z / p)¹⁰, giving the following charges. All denominators
exceed m, so E y ≤ a. The 24 bands for E log₂(a/y) have width
.27 starting at zero, numbered from one.

| Bands | Cutoff for E z | Repeat bound at or below | Repeat bound above |
|---|---:|---:|---:|
| 8–11 | .29 | 1/320,000 | 1/120,000 |
| 12–13 | .26 | 1/950,000 | 1/120,000 |
| Others | .20 | 1/13,000,000 | 1/120,000 |

Run `python radius_slots.py --step` to check the auxiliary bounds,
the tilt trials and the [main trees](../radius_step.jsonl.gz). The
same interval argument as RadiusMesh gives a contradiction on every
leaf. The 763 leaves contribute 3,921 trials. Adding three tilt
trials and 5,319 auxiliary trials gives the stated exception.
Including 2,456 L1 trials and 923 L2 trials gives 12,622 in total.

## Size estimate

Run `python radius_move.py --step --extra`. At 62,500 / 5,600 / 510
marks and 14/11/9 draws, the L0 ticket increases to 8,973,953,436,217.
The commitment count stays at 71,827,453 permutations. Minimum widths
stay at 230/234/233 bits. The geometric model gives mandatory exhaustion
below 7.97 · 10⁻¹⁷ and mandatory tail below .000001735 at 28.3 million
trials. Including the optional windows gives a bound of .00008194.

| Seed | Samples | Mean bytes | Minimum bytes | Mean trials | p99 trials rounded up |
|---:|---:|---:|---:|---:|---:|
| 571019 | 200,000 | 34,174.77 | 33,063 | 22,224,223 | 27,237,968 |
| 820173 | 200,000 | 34,175.21 | 32,970 | 22,244,987 | 27,238,712 |

The mean falls by 12.04 bytes from RadiusMesh to 34,174.99 bytes.
The two samples have no draws below 32 KiB. As the tickets change,
the simulation consumes randomness differently, so the minimum
need not decrease. The individual screens for dropping one draw give
45,081 / 3,933 / 241 marks in `python radius_move.py --step`.
These calculations give no timing measurements.

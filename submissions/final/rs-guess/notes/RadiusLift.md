# Repeated shortening and a smaller loss near the clipping threshold

Use the random base-field domain of [RadiusClosure](RadiusClosure.md),
n = 12,582,912 and distinct points on the union of marks. For L0
take k = 24,838 and m = 67,322. The protocol list cap stays 2⁷⁷.

The following extensions of [RadiusZones](RadiusZones.md) hold
simultaneously outside probability 985 · 2⁻²⁸⁰. For a list above
the cap, use any maximizing law with η = .116. No choice of sites
can meet a whole row. Frequent mass is the sum of their marking
probabilities y divided by m. Outside that group the required
range is **.0010 through .0017**. The last column allows exceptions
to that requirement measured by the sum of their y values.

| Frequent mass | Frequent y | Margin before exceptions, bits | Exceptions up to |
|---|---|---:|---:|
| .740–.760 | .024–.050 | 18,436,244 | 1,541 |
| .760–.780 | .024–.050 | 12,776,155 | 1,067 |
| .780–.800 | .024–.050 | 6,314,162 | 527 |
| .800–.820 | .026–.050 | 2,928,986 | 243 |
| .820–.840 | .030–.050 | 1,058,894 | 87 |

Use the same experiment and proof as RadiusZones with two changes.
The shortening chord β increases from about 2.684 to at least
3.2858, and each slot pays eight bits instead of six. In particular
the coefficient of B decreases by the increase in β. Trial counts
are 984 for the auxiliary bounds and one for the main experiment.
This result still depends on the frequency profile.

## Auxiliary bounds

Each row bounds the number of degree-below-k polynomial labels
marking m = k+g agreements with one table by 2^b. All choices of
labels, marks and table can follow the draws. Use the nine original
auxiliary rows of RadiusClosure first. Then prove these rows from
top to bottom. Only earlier rows enter any proof.

| g | k | b | Trials |
|---:|---:|---:|---:|
| 6,500 | 1,750 | 5,210 | 54 |
| 8,000 | 2,400 | 5,060 | 52 |
| 10,000 | 3,000 | 4,905 | 51 |
| 13,000 | 4,400 | 4,716 | 53 |
| 16,000 | 6,000 | 4,564 | 49 |
| 19,000 | 7,800 | 4,437 | 51 |
| 22,000 | 9,500 | 4,331 | 47 |
| 25,000 | 11,400 | 4,237 | 48 |
| 28,000 | 13,400 | 4,154 | 46 |
| 31,000 | 15,400 | 4,079 | 48 |
| 34,000 | 17,500 | 4,011 | 53 |
| 37,000 | 19,600 | 3,949 | 48 |
| 40,000 | 21,600 | 3,892 | 46 |
| 42,000 | 23,100 | 3,856 | 52 |
| 42,484 | 24,838 | 5,600 | 49 |

The final row is a separate test of the method on the full L0
dimensions. It has no frequency restriction but its count is much
too large for use as the protocol list bound. The first 14 rows
already supply every shortening case used above. Including the
last row brings the auxiliary total to 1,033.

## Induction step

Write a = k/m, p = m/n, N = 2⁴⁸. Maximize the entropy objective
at η = 1/L with L = 480 (700 in the final row). The checker verifies
both endpoint inequalities against 2^b. As in RadiusClosure the
star law has E y ≤ a and E(p/y) ≤ 1. In a trial on t iid slots use
W = k, q = min(.9,.19tp), r = min(.75,f/t), with f from the trial.
Choose occupied sites with probability q and start their masks
with Bernoulli rate r conditioned on at least two successes.
Let Z be that conditioning probability. Apply the adaptive
experiment after the first two hits. Use the basic sequential
bound without claiming any forced pair increments.

Let s count occupied sites, T count hits after the first two, B
sum late counts clipped at k per slot. With the rank prices F,P of
RadiusClosure, the lower score is

    n log₂(1−q) + A s + C B + β T − P(t−1)k − 8t,
    A = F + log₂(q r² (1−r)^(t−2) / ((1−q) Z)),
    C = P + log₂(r/(1−r)) − β.

Compute β as in RadiusClosure, splitting the excess interval at
every earlier gap smaller than g with dimension smaller than k.
At each left endpoint use the best available chord evaluated at
the right endpoint, requiring nonnegative intercept at k. Round
the odds upward in this chord and downward in C. There are at most
32 auxiliary choices, so splitting half the mass equally among them
and losing another factor two for accidental matches costs at most
seven bits. Eight suffices. The repeat deduction is at most
160 m binom(t,2)/N since A,C are positive and A+C+3β ≤ 160.
Thus, except with failure probability 2⁻²⁸⁰ per trial plus the
earlier exceptions, the expected score less this deduction and 280
is nonpositive.

## Saving on clipping loss

For i predecessors let h_i(y) be the chance of at least two hits
and μ_i its star mean. Write d_t(y) = Σ_{i<t} h_i(y)/t. Let X_i be
the random fraction of marks in the next slot with at least two
previous hits. Then E X_i = μ_i and, as in RadiusClosure,
Var X_i ≤ η(1/4+2a) ≤ 4e²,
where e is stored in ten-thousandths. Using the absolute value
formula for min and Cauchy–Schwarz gives

    E min(X_i,a) ≥ min(μ_i,a) − e + G(|μ_i−a|),
    G(v) = e + (v − √(v²+4e²))/2.

G is increasing and concave on v ≥ 0, with G(0) = 0. Take a
crossing c,d with μ_c ≤ a ≤ μ_d. For a group of slots with
predecessor counts i in [u,v), use the following site function J.

* If v ≤ c, use G(h_c−h_v).
* If u ≥ d, use G(h_u−h_d).
* Otherwise use zero.

For each covered i the argument of G has star mean at most
|μ_i−a|. Jensen therefore bounds the gain below by E J. The
checker sums these gains over groups, inserting endpoints at
every trial size. This needs only the two crossing inequalities,
including when successive hit probabilities are very different.

For t ≤ c the sum of the unclipped means is t E d_t and none
exceeds a. For t ≥ d the clipped means sum to at least

    d E d_d + (t−d)a − (d−c−1)(μ_d−a).

Indeed only the last d−c−1 terms of the first d can lose anything
and all subsequent means reach a. Subtract te and add the group
gains to obtain the lower bound on E B/m. Also E T/m = t E d_t
and E s/m = E(h_t/y).

## Directed verification

Run `python radius_lift.py` for the chain and
`python radius_zones.py --lift` for the wider profile check.
The latter checks the chain as well. The original profile check
is still available without the option.

In [the certificate](../radius_lift.json), each case stores g,k,L,
the deviation allowance and the crossing rows. Start at c=1.
A row gives d, a mixture of (t,f,weight) and multipliers for
p/y−1, y−a, h_c−a and a−h_d. Each trial is divided by tm.
Add the four corrections with nonnegative multipliers. Each has
nonpositive expectation. A terminal row d=0 excludes μ_c ≤ a
without trials or the last correction. Otherwise advance c to d.

The checker bisects (0,1] at scale 10¹⁴ to prove positivity on
every interval. It bounds h and d by directed squaring as in
RadiusCrossing. Both increase with y. For J use the lower endpoint
of the positive term and the upper endpoint of the negative one,
clamp at zero and round the square root up. Logs use scale 2²⁴.
The positivity checks contradict the nonpositive expectations,
finishing the induction.

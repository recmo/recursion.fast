# Forcing a moving family without occupancy assumptions

Use the marked-list model and the rank r of [RadiusTangent](RadiusTangent.md).
Write d for the transcendence degree of the anchored polynomial
coefficients (called D there). The evaluation draws are independent and
uniform from a set of 2⁶⁴ field elements. The marked support must have
distinct evaluation points. As usual the table and marked list may
depend on the draws.

For each row, a list with more than 2⁷⁷ labels on L0 or L1, or 2⁷⁶ on
L2, forces a sample of t distinct labels with a family satisfying

    d > α (t−1) k,     r > α (t−1).

The family realizes the full sampled incidence pattern, with the
observed evaluation vector in its projected closure. The number t is
one of the trial sizes in `radius_force.json`. These implications hold
simultaneously except with probability at most 36 · 2⁻²⁸⁰ by a union
bound. They require no assumption on site frequencies, numbers of
singletons, or pair overlaps.

| Layer | n | k | m | α | Range of trial sizes |
|---|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 52,605 | .063811 | 12–561 |
| L1 | 3,801,088 | 1,556 | 2,354 | .028824 | 12–2,384 |
| L1 | 3,801,088 | 1,556 | 4,622 | .073847 | 12–1,230 |
| L2 | 2,752,512 | 101 | 256 | .023251 | 12–10,317 |
| L0 | 15,204,352 | 24,838 | 78,859 | .107381 | 12–572 |

A second conclusion applies when the expected intersection of two
independent uniform labels, with replacement, is at most 1.1 m²/n.
It applies in particular to the near-uniform incidence example of
[RadiusDiffuse](RadiusDiffuse.md), by summing squared site frequencies.
Here t is fixed. Each row gives another sample of distinct labels,
with no occupancy assumptions, on the same good event.

| Layer | m | t | d at least | r |
|---|---:|---:|---:|---:|
| L0 | 52,605 | 1,020 | 1,525,462 | 62–948 |
| L1 | 2,354 | 3,213 | 570,686 | 367–3,212 |
| L1 | 4,622 | 2,632 | 400,393 | 258–2,112 |
| L2 | 256 | 25,400 | 191,148 | 1,893–25,399 |
| L0 | 78,859 | 617 | 2,813,682 | 114–455 |

These are necessary conditions. In particular the variable sample can
be small and the rank lower bound can round up to only one. Neither
table by itself rules out a bad list.

## One prior for several densities

Set K = (t−1)k, F ≤ 64−log₂(W+k) and G ≥ log₂(1+k/W), taking F
positive. Encode the mask of marked labels at every site with at least
two hits and leave all other masks empty. Let s count nonempty masks.
Give an empty mask weight 1. For a specified mask of size c ≥ 2 assign

    z sum_i w_i u_i^c (1−u_i)^(t−c),

where the w_i are positive and sum to at most one. Divide all weights
by 1+z. The product P over sites is a subprobability distribution on
patterns. Define the score

    F s + log₂ P − G K − log₂(K+1).

For each fixed trial, outside an event of probability at most 2⁻²⁸⁰,
every realized pattern with score above 280 has a family with

    F d > score − 280.

Indeed put c₀ = ceil((280−log₂ P+GK+log₂(K+1))/F).
If c₀ ≤ s the fixed-pattern counting argument of RadiusDimension
bounds the probability that all components through the evaluation
vector have dimension at most n−c₀ by P 2⁻²⁸⁰. Sum over patterns.
A surviving component of larger dimension lifts to a family with
d ≥ s−c₀+1 by algebraicity of all multiply hit locations over the
coefficients. If c₀ > s the score cannot exceed 280. Singleton marks
can be restored since they impose no equations and the observed
distinctness condition is open.

## Averages over labels

Draw t labels independently with replacement. Let y be a site's
frequency in the original list, p=m/n, and E_* denote expectation
under weights y/m on positive frequencies. Write

    H(y) = Pr(Bin(t,y) ≥ 2),   M(y) = ty (1−(1−y)^(t−1)).

For each site choose the best single summand in the prior before
taking the expectation over labels. A lower bound for expected score
minus 281, divided by n, is E_* V(y), where

    g_i = F + log₂(z w_i) + t log₂(1−u_i),
    h_i = t log₂(u_i/(1−u_i)),
    V(y) = p max_i [g_i H(y)/y + h_i M(y)/(ty)]
           − log₂(1+z) − (GK+log₂(K+1)+281)/n.

This choice needs no prior knowledge of the actual frequencies. All
summands were paid for. A sample with repeats contributes less than
one bit to the mean upper bound by score ≤ 64n and the collision
probability choose(t,2)/2⁷⁶. Thus a mean above 281 plus any nonnegative
target forces a distinct sample above 280 plus that target.

## Two finite checks

In the first check use W = 16k and for i from 1 to 12 set

    w_i = 1/(i(i+1)),     u_i = min(2^i/t, 1−1/t²).

Each row of the JSON file supplies n, k, m, a multiplier λ and triples
(weight, t, f) with z = tmf/(100n). Weights and multiplier use units
10⁻⁷. The weighted mean of nV/(FK), with the adjustment λ(p/y−1)
added before dividing by the sum of weights, is at least the displayed
α. Since E_* p/y ≤ 1 and λ ≥ 0, some trial meets the target in
expectation. In fact the estimate with 281 leaves strictly positive
room after charging repeats, even at equality.

In the second check w₁ = 1 and the remaining parameters are in the
calls to `moment`. For a lower bound on E_* V add

    (d₀/1000)(p/y−1) + (e₀/1000)(y/p−1.1)

before taking a pointwise minimum. The second adjustment has nonpositive
mean since the expected intersection is sum_j y_j². For the upper
rank bound use the one-rate prior. With at most tm total hits,
−log₂ P ≤ n log₂(1+z) + n max(0,F−g₁) + m max(0,−h₁).
This gives a common cap on c₀. Apply r(m−k) ≤ n+c₀−1−m from
RadiusTangent and r ≤ t−1.

Run `python radius_force.py` with assertions enabled. Logs and powers
are evaluated using the integer routines from the blend checker.
The frequency intervals cover (0,1] with endpoints in units of 10⁻⁸.
Use monotonicity of H and M/(ty), dividing H by the opposite interval
endpoint. In the first interval H/y ≤ choose(t,2)y by the union bound.

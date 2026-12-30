# How often must local polynomial expansions differ?

Use the [13/10/8 domains and marks](RadiusHarmonic.md). The jet of
order h at x is the residue modulo (X−x)ʰ, in every lane. It records
the first h coefficients in powers of X−x. At each site group the
marked labels by jet. Write Dₕ for the total marks outside a largest
class per site, and Rₕ for the number of sites with a repeated jet.

## A test on the actual sample

Except with probability below 2⁻³⁰⁷ the following statements hold
simultaneously for **every** ordered sample of t distinct labels,
every choice of m marks per label and every realization on them.
Let s be the number of sites marked twice or more. If s/n ≥ c, the
last three columns give strict lower bounds. The last column counts
multiply marked sites where all jets of order eight are distinct.

| Layer | m | t | c | D₄/(tm) | D₈/(tm) | (s−R₈)/n |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 45,000 | 1,180 | .760 | 6% | 12% | 28% |
| L1 | 3,180 | 5,690 | .760 | 7% | 14% | 34% |
| L2 | 230 | 36,500 | .795 | 8% | 16% | 39% |

These apply directly to the initial prefix in the whole-domain
[scalar coverage test](RadiusPivot.md#4-stop-at-the-first-square-system-after-a).
Keep the original marks. A realization of the stopped sample restricts
to one on this prefix. In particular every pair at the sites counted
in the last column has some lane whose difference vanishes to order
at most seven. No correlation estimate or prediction rule is needed.
The bounds do not force order one.
See also the [whole-list bounds](#bounds-for-whole-lists-at-arbitrary-coverage) for the larger BEEP caps.

The same table holds for averages over uniform samples without
replacement if mean s/n ≥ c, by the linear inequalities below.
For a fixed list realization the expected sample Dₕ/(tm) is at most
the full list's disagreement fraction, by testing the full list's
largest classes on the sample. In particular the disagreement bounds
apply to that list. Even s/n ≥ .47 forces D₄ > 0, and s/n ≥ .23
forces D₈ > 0.

## One experiment for each order

Take h = 4 or 8 and j = ⌈k/h⌉. As in the
[coefficient splitting argument](notes/RadiusJets.md#passing-to-ordinary-marks),
write each lane over an algebraic closure as

    f(X) = Σ_{a<h} Xᵃ gₐ(X)ʰ,        deg gₐ < j.

This is injective by grouping coefficients modulo h. Modulo (X−x)ʰ
each h-th power reduces to its value at x, so a jet specifies exactly
the evaluations of the expanded tuple. Keep one largest class per
site. The resulting sample has tm−Dₕ marks, Rₕ multiply hit sites
and U ≤ n occupied sites.

Use binary logs and Q = 2⁶⁴. Put

    P = log(Q/j),    A = log(Q/(2j binom(t,2))),
    B = (j/m) log(Q(m−j+1)/(jn)),
    C = n + Pj(t−1) + t log(j+1) + 310.

We claim that, except with probability at most 2⁻³¹⁰,

    A Rₕ + B(tm−Dₕ−U−Rₕ) ≤ C.                              (1)

Use the [sequential rank experiment](Radius.md#1-charge-rank-only-when-a-location-is-fresh)
with degree bound j and W = j. At each site independently choose
empty with probability half and otherwise a uniform pair of slots.
Use the first two retained hits at every multiply hit site as the
witness pair. Expose a location on its second hit. Before the new
exposures in a slot, choose a uniform integer from 0 through j and
a uniform subset of that size from all n sites. Abort if any chosen
site lacks a previous pair. Require the current polynomial to match
the earlier value at each chosen site.

For L retained hits after a previous pair in this slot take
b = min(L,j). Every b-subset of them works. It gives b independent
constraints on the new coefficients by Vandermonde. The rank left
for fresh tests is at most j(t−1) minus the sum of these b's.
After paying log(j+1) separately, the gain per slot is at least

    Pb + log binom(L,b) − log binom(n,b) ≥ BL.

For L ≤ j use binom(n,L) ≤ nᴸ and P−log n ≥ B. From j to m the
left side is concave by consecutive binomial ratios. At m each
factor in binom(m,j)/binom(n,j) is at least (m−j+1)/n, proving
the other endpoint. Summing uses Σ L = tm−Dₕ−U−Rₕ. The pair prior
costs n bits plus log binom(t,2) bits per pair, and each fresh test earns
log(Q/(2j)) before rank. Markov at 2³¹⁰ proves (1).

In all rows A > B > 0. Deleting Dₕ marks loses at most Dₕ multiply
hit sites, so Rₕ ≥ s−Dₕ. Consequently

    A Dₕ ≥ (A−B)s + B(tm−n) − C,       Rₕ ≤ C/A.

These give the first table with six rational comparisons.

## Bounds for whole lists at arbitrary coverage

For any one prescribed jet per site, at most 2ᵇ distinct labels can
agree with it at w sites. These five rows together cost less than
2⁻³¹¹ in exceptional probability.

| Layer | h | j | w | b | u | C | T | g | z₀ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| L0 | 4 | 6210 | 41000 | 96 | 10 | 4800 | 5300 | 1.15 | 5 |
| L0 | 8 | 3105 | 22500 | 106 | 10 | 4800 | 10600 | 1.20 | 5 |
| L1 | 4 | 389 | 3170 | 74 | 5.5 | 20000 | 29500 | 1.30 | 7 |
| L1 | 8 | 195 | 1740 | 74 | 5 | 40000 | 59000 | 1.25 | 7 |
| L2 | 8 | 13 | 138 | 104 | 6 | 180000 | 260000 | 1.10 | 8 |

Apply the same coefficient splitting and use only the singleton
degree range in the [width bound](RadiusWidth.md), with j₀ = j and
w₀ = w. Here C is the width parameter. The five rows require fewer
than 2¹⁹ trials at 330 bits. For a list of N > 2ᵇ labels take a
largest jet class at each site as prescription. Then

    Dₕ/(Nm) ≥ (1−2ᵇ/N)(m−w+1)/m.

Run `python radius_jet_counts.py` and `python radius_width.py` for the
directed arithmetic and the exponential constants. These are restrictions
on any counterexample. Ordinary value agreement alone leaves the
remaining coefficients of the jet free.

## Optional transfer from a smaller domain

The remaining order-four L2 entry uses the earlier
[225-mark theorem](notes/RadiusJetGlobal.md#uniform-list-theorem-for-jets).
Its band certificates are separate from the algebraic comparisons
above. On the new domain, **at most 2⁸² labels can match 228 jets**
of order four, except with probability below 2⁻²⁶¹. As before this
also bounds ordinary lists at degree below 26, since the earlier
theorem applies to arbitrary expanded tuples.

Here is the domain comparison. Write n = 2,621,440 and a = 2,490,368.
If the new bound fails, fix a witness with N > 2⁸² labels and exactly
228 marks per label. Take a uniform a-subset of sites independently
of the draws. Conditional on the original domain, each fixed label
retains at least 225 marks with probability

    p = Σ_{i=225}^{228} binom(a,i) binom(n−a,228−i) / binom(n,228)
      > 2⁻⁹.

The retained fraction of labels has mean p and is at most one.
Hence the probability of retaining more than 2⁷² labels is at
least p−2⁷²/N > 2⁻¹⁰. No independence between labels is used.
The restricted sites in index order have the original iid law of
length a. The earlier theorem costs 358 · 2⁻²⁸⁰ on that law, so
the new exception costs at most 2¹⁰ times as much. This argument
allows the original table to depend on every draw.

The [second-moment transfer](RadiusTransfer.md#keeping-all-marks)
also gives **at most 2⁹⁰ labels matching 225 jets** on the same
domain, except with probability below 2⁻²⁶⁷. Use h = 25 in that
lemma because two distinct expanded tuples of degree below 26
agree on at most 25 sites. Its multiplier is below 16. The checker
for this additional row is `radius_transfer.py`.

Run `python radius_jet_global.py` for the older certificate. The
hypergeometric comparison is in `radius_jet_counts.py`.

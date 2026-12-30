# A global bound for agreement on higher derivatives

This removes the frequency and covariance hypotheses of
[RadiusJets](RadiusJets.md) for multiplicities four and eight.
[RadiusSlopes](RadiusSlopes.md) subsequently treats order two on L0
and the larger-middle L1 layout. Ordinary agreement remains open. Use the same balanced domains, binary characteristic, independent
draws from a set of size 2⁶⁴, and distinct locations on the union of
marked sites. Each label is a distinct tuple of polynomials of degree
below k. A jet of order h here means the tuple of residues modulo
(Z−x)^h at a site with location x. Thus it includes Hasse derivatives
of orders 0 through h−1.

## Uniform list theorem for jets

Except with probability below 2⁻²⁶⁸ in total, the following holds for
all six rows simultaneously. Choose any one jet per site after seeing
the domain. At most B labels can match the chosen jets at M or more
marked sites. No ordinary received table is needed for this statement.

| Layer | n | k | h | Reduced dimension | M | B |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 14,155,776 | 21,734 | 4 | 5,434 | 32,000 | 2⁷¹ |
| L0 | 14,155,776 | 21,734 | 8 | 2,717 | 16,800 | 2⁷¹ |
| L1 | 4,980,736 | 1,362 | 4 | 341 | 2,350 | 2⁷¹ |
| L1 | 4,980,736 | 1,362 | 8 | 171 | 1,350 | 2⁷¹ |
| L2 | 2,490,368 | 101 | 4 | 26 | 225 | 2⁷² |
| L2 | 2,490,368 | 101 | 8 | 13 | 132 | 2⁷² |

Consider now an ordinary list of more than L labels, each with m
chosen marks on one received table. In each column below the percentage
is a lower bound for the fraction of marks outside the largest classes
of the indicated jets, choosing the classes separately at every site.

| Layer | m | L | Outside top one, h=4 | Outside top one, h=8 | Outside top two, h=8 |
|---|---:|---:|---:|---:|---:|
| L0 | 48,902 | 2⁷⁷ | 34.0% | 64.6% | 30.3% |
| L1 | 3,065 | 2⁷⁷ | 22.9% | 55.1% | 11.5% |
| L2 | 228 | 2⁷⁶ | 1.6% | 39.8% | 0% |

Indeed arrange the top r classes into r jet tables, completing missing
entries arbitrarily. At most rB labels can reach M agreements on any
of these tables. Each other label misses their union on at least
m−r(M−1) marks. Thus a lower bound when positive is

    (1−rB/L) (1−r(M−1)/m).

The same estimate applies to arbitrary predictors and to any sublist
with its own size in place of L. In particular one may select labels
successively. Given any r tables determined by the previous labels,
at least the list size minus rB minus the number already chosen remain
available with this many misses. This works even if the table at a
site always predicts the jet of the earliest hit there. A miss can
occur at a site with no earlier hit, so it need not yield an additional
independent equation.

## Proof of the theorem

Apply the coefficient splitting in [RadiusJets](RadiusJets.md). Over
the algebraic closure, group coefficients by their residue index
modulo h and take h-th roots. The resulting tuple has dimension bound
d=ceil(k/h) per lane. This map is injective and matching a prescribed
jet is ordinary agreement of the resulting tuple with its prescribed
value. All locations are unchanged. A separating scalar projection is
available on any finite sublist.

Use just the prefix trials of [RadiusBlend](RadiusBlend.md), substituting
d for the dimension and M for the mark count. In the row order above
the following parameters suffice. X is the nominal price, rounded down
on the same binary grid as in that proof.

| Layer | h | u | Excess fraction | N | X | Bands | Trials |
|---|---:|---:|---:|---:|---:|---:|---:|
| L0 | 4 | 6 | .0670 | 311,933 | 50.6 | 22 | 80 |
| L0 | 8 | 5 | .0820 | 5,503,549 | 51.6 | 28 | 120 |
| L1 | 4 | 4 | .1055 | 115,840,985 | 54.6 | 42 | 209 |
| L1 | 8 | 4 | .1055 | 12,616,121 | 55.6 | 21 | 122 |
| L2 | 4 | 7/2 | .1233 | 32,772,634 | 57 | 76 | 358 |
| L2 | 8 | 7/2 | .1233 | 5,068,521 | 57 | 49 | 214 |

For clarity the fractional exponent uses the same extremum. Maximize
the sublist size divided by its fractional prefix width to power u.
If a fraction b of labels exceed d prefix hits with conditional mean
d(1+e), the narrower width available to them gives b ≤ (1+e)^(-u).
Maximizing e/(1+e)^u bounds the mean excess divided by d. With v=2u
the squared bound is 4(v−2)^(v−2)/v^v. The sublist has size at least
B(M/n)^u ≥ N, also checked by squaring. These estimates apply for
any positive width. No regional split is necessary.

Run `python radius_jet_global.py` with assertions enabled in this
directory. The JSON file supplies the six sets of band multipliers
and prefix mixtures. The checker verifies the price, both squared
inequalities, and the complete cutoff cover for each case. It calls
the directed integer prefix checker after setting the corresponding
domain, dimension, marks and prices. Its cached site probabilities
depend only on the frequency grid and trial size. A violating list
forces a score above 280 bits in one of 1,103 trials. The union
bound is 1,103 · 2⁻²⁸⁰ < 2⁻²⁶⁸.

The distinctness assumption still requires separate duplicate-point
accounting in a submission. Matching on values alone does not determine
higher derivatives, so these numbers cannot be used directly for draw
prices or proof-size estimates.

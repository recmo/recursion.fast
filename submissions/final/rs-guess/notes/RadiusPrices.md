# Charging a different mask rate at each occupied site

Use the L0 model of [RadiusSpectral](RadiusSpectral.md). Draw
n = 12,582,912 independent uniform points from 2⁶⁴ distinct field
elements. Consider more than 2⁷⁷ distinct polynomial tuples of degree
below k = 24,838, each marking m = 83,000 agreements to one table,
with distinct evaluation points on the union of marks. All choices
of table, labels and marks can follow the draws.

The proof uses the sampling law in RadiusSpectral with N = 2²³
and η = .102. The same strict inequality log₂(nk/m²) < 54η
excludes capped labels. The change is in how the trimmed patterns
are described. A site with many hits before trimming can still
benefit from a high rate even though the retained count depends
on all the other sites. We use a lower bound on the chance that
each late hit survives, without any independence assumption about
those decisions.

## A mixture at each site

Use [RadiusBlend](RadiusBlend.md)'s trimmed trials with t slots,
support probability q and base mask rate r. Conditional on a site
being in the support, draw a rate according to one of the following
rows, then sample a Bernoulli mask of that rate conditioned on having
at least two hits. The row is fixed for the trial. The choices of
rates are independent across sites.

| Mode | r | .025 | .12 | .45 |
|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 | 0 |
| 1 | .94 | .05 | .006 | .004 |
| 2 | .65 | .25 | .06 | .04 |

All rates are part of one prior. At any occupied site, lower-bound
its mask probability by any one positive component times its weight.
The component used for the bound can depend on the site's frequency.

Write s for the number of sites with at least two hits. Keep both
first hits at each of these sites. As in [RadiusTrim](RadiusTrim.md),
for each slot with L late hits keep any min(L,k) of them. Write
B for the sum of those retained late counts and T for the sum
before trimming. Each resulting pattern has codimension at least
s+B−K with K = (t−1)k. Take β rounded down from
log₂ binom(m,k)/(m−k) to units of 2⁻²⁴.

For a fixed distinct sample, choose the retained subset uniformly
in each slot, independently across slots. The sum of the realized
pattern weights is at least the number of choices times their
geometric mean. The logarithm of the number of choices is at least
β(T−B). A specified late hit survives with probability min(1,k/L),
between a = k/m and one.

For a rate v with positive weight α_v let R_v be log₂(v/(1−v))
rounded down in the same units as β. Put Z_v = Pr[Bin(t,v) ≥ 2].
Use F and G from RadiusBlend. Define

    c_v = F + 2R_v + log₂(α_v q/((1−q)Z_v)) + t log₂(1−v) − 2β,
    c_b = F + R_r − β,
    g_v = min(R_v−R_r, a(R_v−R_r)).

For directed bounds, round c_v and g_v down as in the checker.
Since R_v and R_r are already rounded numbers the decomposition
R_v = R_r + (R_v−R_r) is exact. Each retained late hit pays the
common R_r and the difference for its site's component. Averaging
the second term over trimming gives at least g_v per original late
hit, including when the difference is negative.

Thus for any fixed assignment v_j of components to sites a lower
score after averaging over trimming is

    Σ_{j:C_j≥2} [c_{v_j} + g_{v_j}(C_j−2)] + c_b B + β(T+2s)
        + n log₂(1−q) − (F+G)K − log₂(K+1),

where C_j is the raw occupancy. The prior has not been multiplied
by the number of assignments. Each assignment gives a lower bound
on the same sum over patterns.

## Expectations and interval check

Draw the slots independently from the spectral law. Replace repeated
identities with unused labels carrying no marks. Each deleted hit
loses at most max(c_v,g_v) in its site's bracket, at most c_b from
B, and at most 3β in the multiplicity term. A deletion can promote
the third hit to second but can remove only one late hit overall.
The checker bounds the sum of the three costs by 160 bits for each
component. Deduct 160 m binom(t,2)/N for repeats.

Write y for the site frequency, H = Pr[Bin(t,y) ≥ 2], and
M = t(1−(1−y)^(t−1)). The expected site contribution including
β(T+2s), divided by y, can be bounded below by

    max_v [(c_v−2g_v) H/y + (β+g_v) M].

Indeed the mean number of original late hits at that site is yM−2H.
Use the maximizing component at each frequency. The checker bounds
H/y on [l,h] below by H(l)/h and above by binom(t,2)h and, for
positive l, by H(h)/l. The zero-hit recurrence after t−1 draws
has interval width at most t−1 in its integer units, by induction.
This gives both bounds for M. Each coefficient selects the bound
of the appropriate sign. In mode zero the expression reduces to
the original trimmed score.

Use the same variance bound, square-root tangents and nonnegative
constraint combinations as RadiusSpectral for B. Each trial includes
its mode just before its tangent parameters. The outer intervals
[el,eh] constrain the mean of log₂(a/y) in units of 54/200. They
cover the entire range because log₂(a/p) < 54η. All other scales
are unchanged.

## Result

Run `python radius_spectral.py --prices` with assertions enabled.
The data in `radius_prices.json.gz` has 2,495 leaves over 13
intervals. Of the 15,022 fixed trials, 8,804 use multiple rates.
Under the marked-list hypotheses above, the probability of a list
above the cap is at most 15,022 · 2⁻²⁸⁰ by the trimmed-pattern
count and a union bound. There is no separate charge for the
component assignments. The L0 marked decoding radius rises from
99.31653% to 99.34038%.

Together with 470 trials from [RadiusMove](RadiusMove.md) for L1
and 474 from [RadiusIdentity](RadiusIdentity.md) for L2, this costs
15,966 · 2⁻²⁸⁰. Adding three repeated-point allowances of 2⁻²⁶⁴
keeps the total below 4 · 2⁻²⁶⁴.

## Selector cost

Use `python radius_move.py --prices` and add `--extra` for the
larger holdouts. The 15/11/9 draw counts and 20 extra positions are
unchanged. The L0 ticket threshold rises to 25,661,751,370,708.
The minimum widths become 232, 230 and 233 bits. In this model
mandatory search exceeds 28.3 million trials with probability below
.00001230 and nonce exhaustion has probability below 8.45 · 10⁻²⁵.
The commitment work remains 71,827,453 permutations. Keep the
16,568 fixed bytes. Each row averages two independent holdout seeds
and reports the larger p99 as in RadiusSpectral.

| Samples per seed | Windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|---:|
| 50,000 | 25 | 35,078.30 | 22.513 M | 27.261 M |
| 50,000 | 26 | 35,068.54 | 23.211 M | 28.307 M |
| 200,000 | 25 | 35,078.96 | 22.503 M | 27.262 M |
| 200,000 | 26 | 35,068.06 | 23.191 M | 28.306 M |

At 25 windows the smaller holdouts save 40.75 bytes on average
against RadiusSpectral. The mean is still 2,310.30 bytes above
32 KiB and no sample reached the target. At 26 windows the p99
exceeds the 28.3 M reference. The individual 14-draw threshold
is still 66,771. These are selector estimates. This configuration
has no measured verifier or secure-step times.

# A seventh-power prefix bound for L2

On the [transfer domains](RadiusTransfer.md), one extra initial L2
[BEEP sample](RadiusBEEP.md) allows a list cap of 2¹³⁶ with repriced
probes. This gives **500 marks** at n = 2,621,440 and k = 101,
a marked radius of 99.98093%. The previous 2¹¹⁶ bound needs 510.
[Shortening](RadiusShorten.md) improves this to 497 marks at 2¹³⁴.
The target of 230 remains open.

Draw n locations independently and uniformly from 2⁶⁴ distinct field
elements. Except with probability at most **701 · 2⁻²⁸⁰**, every
common table has at most 2¹³⁶ distinct polynomial tuples of degree
below k marking m = 500 matches each, with distinct locations on the
union of marks. Tables, tuples and marks may depend on the draws.
The protocol allows 20 more positions for repeats separately.

## One bound for all prefix losses

Take any violating finite list. Set u = 7, ρ = 1167/1000 and b = ρk.
Among nonempty sublists maximize M/wᵘ, where M is the size and w
the least fractional width covering b marks on average. Sort sites
by decreasing mark frequency and split at most one site. The initial
width is at most nb/m by taking a constant fraction of all sites.
Thus for x = w/b the selected size satisfies M > 2¹³⁶(xm/n)ᵘ.

Let c be the fractional count on a uniform selected label. Then
E c = b. For a fraction r of labels with mean z in this prefix,

    r z ≤ b r^((u−1)/u).

For z ≥ b scale the prefix by b/z and use maximality. For z < b
the inequality is immediate. Applying the tangent at 1 to the
complement of each single label gives c ≥ b(u−1)/u ≥ k.
Applying the same subset bound to the labels with c > h gives

    E (c−h)₊ ≤ D(h) = bᵘ (u−1)^(u−1) / (uᵘ h^(u−1)),   h > 0.

For an algebraic proof put r = sᵘ. Apply AM–GM to h sᵘ/(u−1)
repeated u−1 times and D(h) once. Their sum dominates b s^(u−1).
Equivalently the subset inequality itself can be raised to power u
before applying AM–GM. Randomly including the split site with its
fractional weight preserves the mean and every integer hinge because
the two possible counts are consecutive integers. Both counts are
at least k.

The larger list pays for the smaller retained fraction (m/n)ᵘ.
This lets us move the prefix mean from 1.334k to 1.167k. We use
D(b) ≤ .0567b and D(k) ≤ .1671k. The latter was .3341k in the
fourth-power argument.

## Substitution in the counting proof

Use the [weighted counting argument](notes/RadiusBlend.md) with
[distinct labels](notes/RadiusIdentity.md). The following are the
places where the changed prefix estimate enters.

* Use D(k) for the prefix excess. For the interpolation multiplicity
  in [RadiusBasis](notes/RadiusBasis.md), write log₂ binom(C,k)
  as a sum of decreasing increments log₂(h/(h−k)) for k < h ≤ C,
  with C the rounded count. Summation by parts uses
  E min(C,h)−k ≥ b−k−D(h) for k < h < m and b−k at m.
  The [adaptive rank](notes/RadiusAdaptive.md) trial uses the same
  integer hinge at floor(k/(1−α)) for 0 ≤ α < 1.
* For [clipping](notes/RadiusCut.md) use D(b) at the center and
  D(13m/25)/m for the excess of c/m over 13/25. The per-mark
  interpolation credit β = .898 satisfies
  2^(898(m−k)) ≤ binom(m,k)^1000.
* In the [hottest k marks](notes/RadiusTop.md) estimate, let z be
  the common lower bound for prefix late probabilities. For weight
  0 < λ ≤ 1 the lost credit is at most
  (1−z) E (λc−k)₊ ≤ (1−z) λ D(k/λ).
  This is k(1−z)(ρλ)ᵘ(u−1)^(u−1)/uᵘ, also valid at λ = 0.
  Use fractional c here. The [pool](notes/RadiusPool.md) and
  [unequal hit probabilities](notes/RadiusRipple.md) estimates
  only need M ≥ 10⁸ for thinning, which holds in both ranges.

## Finite certificate

| Width x | Lower bound N on M | Cutoff bands | Trials |
|---|---:|---:|---:|
| 1 through 42 | 800,000,000,000,000 | 37 | 145 |
| 42 and above | 184,431,466,598,400,000,000,000,000 | 84 | 556 |

Run `python radius_blend.py 2 --seven` with assertions enabled.
The [weights](radius_seven.json.gz) are fixed before the random draws.
The checker verifies N at each left endpoint and covers the entire
cutoff interval [0,1] in each range. It bounds the weighted gain
separately inside and outside the prefix by directed interval
arithmetic. A random mark is inside with probability b/m. The
weighted lower bound after reserving 280 bits per trial is positive
in every band. Hence a violating list forces at least one trial
past its counting threshold. Union bounding the 701 trials gives
the stated exception. The proof needs no optimality claim about the
weights. A formalization can separate the subset and hinge lemmas
from checking the rational inequalities.

## Cost of growing the list

Run `python radius_budget.py --seven`. With one extra initial sample
on L0 and L2, the L2 seed price is 50,325 and its four cut prices
are 381,097 / 79,698 / 16,583 / 3,432. At the proven thresholds
66,160 / 5,600 / 500, mandatory searches average **2.013 billion**
trials for 13/10/8 draws and 3.664 million for 14/11/9.

For a separate conditional test keep caps 95/77/136 in bits and
assume 45,000 / 3,180 / 230 marks. The two suffixes still total
48 bytes. After the usual swap of fields 4 and 14, exchange fields
1 and 16, then 8 and 17 (zero-based) to give L2 more nonce space.
The modeled mandatory exhaustion bound is below 4.76 · 10⁻¹⁶.
Two holdouts of 200,000 streams each (917243 and 648137) average
32,707.31 bytes, with 61.54% below 32 KiB and 1.26% above the
28.3 million trial budget. These figures assume all three open
bounds. The proposed packing, verifier time and secure replay time
remain untested in the implementation.

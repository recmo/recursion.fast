# One region with excess marks at the 14-draw threshold

Use [RadiusConcentration](RadiusConcentration.md)'s L0 model with
n = 12,582,912, k = 24,838 and m = 66,771. For a label U and a set
of sites P define the excess

    e(U,P) = |U ∩ P|/m − |P|/n.

Except on one event of probability at most 368 · 2⁻²⁸⁰, every
list of more than 2⁷⁷ labels forces at least one of these alternatives.

* One region P has mean excess above .195 over 2⁴⁶ labels.
* One region P has mean excess above .195 over 2³¹ labels whose
  mean pairwise overlap also exceeds 972 marks, including repeats.

The same P works throughout the selected group in each alternative.
There is no requirement that P be fixed before the evaluation draws.
In either case, more than 39 million labels individually have excess
above .18 on one region, exceeding the uniform prediction by over
12,018 marks each. Indeed the fraction above .18 is greater than
(.195−.18)/(1−.18) = 3/164. The first alternative gives more than
1.28 trillion such labels.

These are necessary conditions. To obtain an unconditional 14-draw
result one still needs to rule out both alternatives or obtain a
different contradiction. In particular P need not be as small as
the interpolation regions from [RadiusRegion](RadiusRegion.md).
Nor is it required to have the same set of marked positions for
the different labels.

## Proof

Use the notation of RadiusConcentration. Define V(w) to be the
total variation distance of the site law from uniform. Thus

    V(w) = max_P E_w e(U,P) = E_* (1−p/y)₊,

by taking the sites where y > p.

Maximize D(w) + η H(w) with η = .047 and atoms at most 1/N,
where N = 2⁴⁶. Write M for the original list size. If V(w) > .195
take a maximizing P and the N labels with largest excess on P.
The equal-weight mean on those labels is at least the weighted mean
because each atom is at most 1/N. This proves the first alternative.

If at least 2³¹ labels are capped, the gradient argument of
RadiusConcentration gives a subset B of that size satisfying

    D(B) ≥ D(A) + .047 log₂(M/N) > 31 · .047 = 1.457.

Here A is the original list. By [RadiusCore](RadiusCore.md), V(B) > .195
except on the event covered by its 32 trials. This excludes the
previous alternative with D(B) > 1.457 and V(B) ≤ .192.
Taking the maximizing P for B gives the second alternative, since
its pairwise mean is at least (m²/n) 2^D(B) > 972 by Jensen.

In the remaining case V(w) ≤ .195 and the capped mass is less than
2³¹/N = 2⁻¹⁵. Apply the exceptional-label variance estimate from
RadiusConcentration with η = .047, including the additive 3 · 2⁻¹⁵
charge. Replace the upper divergence constraint there by

    (1−p/y)₊ − .195.

Its site-law mean is nonpositive. This function is monotone and
extends by zero before subtracting .195 at y = 0. The remaining
constraints and trial argument are unchanged. The integer checker
excludes this last case by 98 leaves with 336 trials. Run
`python radius_spectral.py --variation` with assertions enabled.
Its data is in `radius_region_tv.json.gz`. Run
`python radius_core.py` for the additional 32 trials.

Together with the 108 trials of RadiusConcentration the marked
failure probability is at most 476 · 2⁻²⁸⁰. The two results may
select different sublists. The duplicate-point allowance remains
separate.

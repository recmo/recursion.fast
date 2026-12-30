# Two rates for the first pair

Use the random domain and agreement convention of
[RadiusLadder](RadiusLadder.md). With n = 12,582,912, outside probability
2,863 · 2⁻²⁸⁰ the following bounds hold simultaneously for every table.
A row bounds by 2^b the number of degree-below-k labels marking k+g
agreements each.

| g | k | b | New trials |
|---:|---:|---:|---:|
| 33,000 | 19,400 | 1,602 | 81 |
| 36,000 | 21,600 | 1,574 | 85 |
| 38,000 | 23,200 | 1,557 | 85 |

Each row uses the same 45 earlier rows of RadiusLadder, charged once
at 984 + 1,628 trials. All 48 fit the eight-bit branch allowance.
For example at L0 dimension 24,838, target 63,000, W = 2, late rate
.004 and loss 5,000, these rows increase the available slope from
about 4.933 to 5.051 bits per excess hit. This is a local improvement.
The slope for rate .001 and zero loss stays at 4.4444 to four decimals.
A full certificate at 63,000 would still need to cover all profiles.

## Prior and score

Use the maximizing law of RadiusLadder with L = 240, N = 2⁴⁸,
m = k+g, a = k/m and p = m/n. The checker verifies the cap inequality
for each row. Use the score of [RadiusSlots](RadiusSlots.md) including
the sequential debit. For a trial (t,f,z,q₀,w) set

    W = floor(k/w),  q = min(.94,q₀tp/100),
    r = min(.75,z/t),  r₀ = min(.75,f/t).

Independently occupy each site with probability q. On occupancy
choose x = r with probability .52 or x = r₀ with probability .48.
Take the first pair in t Bernoulli(x) draws conditioned on at least
two hits, an event of probability Z(x). Discard subsequent draws.
Use the same late rate r for either component, with the branch
adjustments of [RadiusSplit](RadiusSplit.md).

For a given earlier hit and second hit in slot i+1, the component
with weight α contributes pair mass q α x² (1−x)^(i−1)/Z(x).
Including the zero factors for the t−i−1 remaining slots, its price is

    A(x,α) + (t−i−1) log₂((1−r)/(1−x)),
    A(x,α) = F + log₂(q α x² (1−x)^(t−2) / ((1−q) Z(x))).

The log of the sum of masses dominates either component's log.
Write h_i(y) for the chance of at least two hits in i draws of rate y,
d_t = Σ_{i<t} h_i/t and E★ for the site law with weights y/m.
The expected number of slots after the second hit, counted as zero
if it never occurs, is t d_t. Thus normalized by tm the expected
pair contribution is at least the star mean of

    max(A(r,.52) h_t/(ty),
        A(r₀,.48) h_t/(ty) + log₂((1−r)/(1−r₀)) d_t/y).

The maximum is taken separately at each y after averaging over slots.
The actual pair price is positive by the first component and at most
F+5 since q ≤ .94. The deletion argument of RadiusSlots loses at most
F+5+β+c_B+c_A per deleted mark, below 160 by direct check. Here
c_B = F + log₂(r/(1−r)) − β and c_A = P−F. The checker uses its
rounded score throughout, rounding P up since Σ A_i ≤ (t−1)k.

## First-hit clipping

Use the crossing c,b and the grouped correction J from RadiusLadder
for the clipped late counts B_i. Through the first min(c,max(1,⌊b/3⌋))
slots use the same bound for A_i ≥ B_i. For the remaining groups
[s,e) use u_i = 1−(1−y)^i. The fraction X of next marks with at
least one predecessor has mean E★ u_i. The same variance bound V
applies because u_i(1−u_i)y/(1−y) ≤ y(1−y)^(i−1) ≤ min(y,1/i)
for i ≥ 1, using limits at one. Cauchy–Schwarz and concavity give

    E min(X,a) ≥ a + J(E★ u_i − a) ≥ a + E★ J(u_s − h_b).

Here J is increasing even on negative arguments and E★ h_b ≥ a.
This gives a separate lower bound for A_i/m after clipping.

Run `python radius_dual.py` with assertions enabled. The
[checker](../radius_dual.py) uses the [crossing rows](../radius_dual.json)
and nonnegative multipliers of [RadiusLift](RadiusLift.md).
The directed interval check handles a negative A(r₀,.48) using
an upper bound for h_t/(ty), at most one even near zero. Each
strictly positive mixture contradicts the nonpositive expected
score outside the stated union of trial exceptions.

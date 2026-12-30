# A block calculation for the main trials

Use the [sparse witnesses](RadiusSparse.md) unchanged. The aim is
to avoid building a table for all predecessor counts. The calculation
below needs only the requested block lengths and their halves. It
also removes downward variation, the search for the sign change of
the price, and the two separate secants for the branches of a maximum.

The [coarser witnesses](RadiusCoarse.md) further reduce the group
count and let cells reuse the same block data at shared frequencies.

## One concatenation identity

At frequency y write x = 1−y. Work in pairs with coordinatewise
addition and multiplication

    (a,b) · (c,d) = (ac, ad+bc).

This is multiplication modulo X². The pair Hᵢ = (x,y)ⁱ consists of
the probabilities of zero and exactly one hit after i draws.
Store three pairs for a block of length r,

    Hᵣ,    Sᵣ = Σ_{i=1}^r Hᵢ,    Wᵣ = Σ_{i=1}^r (i−1) Hᵢ.

Splitting the sums after a gives

    H_{a+b} = Hₐ H_b,
    S_{a+b} = Sₐ + Hₐ S_b,
    W_{a+b} = Wₐ + Hₐ (W_b + a S_b).

Start with lengths 0 and 1, splitting a requested length into its
floor and ceiling halves. At each depth there are at most two
different lengths for a single request. All entries are nonnegative,
so products of lower bounds round down and products of upper bounds
round up. No division by y is needed, including at the first cell.

For predecessor counts a+1 through b set r = b−a. The two pairs
Hₐ Sᵣ and Hₐ Wᵣ give the ordinary and index-weighted probabilities
on this range. In particular if the price is p + (i−a−1)d with
d ≥ 0, the one-hit contribution is the second coordinate of

    p Hₐ Sᵣ + d Hₐ Wᵣ.

Only p can require an upper bound. Subtract the first coordinate
of Hₐ Sᵣ from r to sum the one-hit tail. Subtract both coordinates
to sum the two-hit tail.

## One error per block

Use the [common affine parameter](RadiusChords.md) for a cell [l,h]
with width Δ. Put f = a+1 and

    G = Δ² binom(b,2)/4,    C = Δ²/(4l²),
    E₂ = min(C, G (1−l)^max(0,f−2)),
    E₃ = min(C, G, G max(0,b−2) h (1−l)^max(0,f−3) / 3).

Omit C at zero. For j equal to 2 or 3 these bound
Δ² Pᵢ(j)/(4y²) throughout the block, where Pᵢ(j) is the binomial mass.
Use Pᵢ(j) ≤ 1 and Pᵢ(j) ≤ binom(i,2)y² as in the
[auxiliary proof](RadiusBlocks.md#one-interpolation-bound-for-every-trial-length).
For the remaining bounds expand the mass, bound i by b in the
coefficient and by f in the exponent of 1−y. At y = 0 interpret
the quotient after polynomial cancellation.

Write Aᵢ = i(i−1)(1−y)^(i−2) and
Bᵢ = i(i−1)(i−2)y(1−y)^(i−3), truncating the subtractions in
the exponents at zero. The one-hit and two-hit tails have second
derivatives −Aᵢ and Aᵢ−Bᵢ respectively. These polynomial identities
hold even at y = 0 and y = 1. The preceding mass bounds give
Δ² Aᵢ/8 ≤ E₂ and Δ² Bᵢ/8 ≤ 3E₃.

If F″ ≥ −2C for C ≥ 0 then F(y)+Cy² is convex. Its chord bounds F
above by the chord of F plus Ct(1−t)Δ² ≤ CΔ²/4. Apply this to
each tail and its negative. Subtract the second tail's bounds from
the first to get the last row, reversing the bounds on the subtrahend.
The [Lean proof](RadiusGroupErrors.lean) uses this same argument.

| Quantity | Subtract at both ends for lower | Add at both ends for upper |
|---|---:|---:|
| One-hit tail | 0 | E₂ |
| Two-hit tail | E₂ | 3E₃ |
| Exactly one hit | 3E₃ | 2E₂ |

For a sum multiply the error by r. For the weighted sum multiply
by r(r−1)/2. A cut at i uses the singleton block f = b = i.
These corrections are uniform over all indices of the block.

## One secant for the entire squared maximum

At either frequency endpoint let wᵢ be the exact tail, L and U the
lower and upper errors above, and A and B the corrected centers in
[the grouped score](RadiusGroups.md#1-reduce-a-group-to-three-sums).
The endpoint upper bound for the squared radius is

    F(wᵢ) = max(0, wᵢ + U − A, B − wᵢ + L)².

The maximum is nonnegative and convex, so F is convex by the
square inequality. Use a lower bound s on the first exact tail and
an upper bound t on the last at this same frequency endpoint.
Monotonicity in i puts every wᵢ in [s,t]. Therefore

    Σ F(wᵢ) ≤ r F(s) + (F(t)−F(s))(Σ wᵢ−rs)/(t−s).

For equal ends take r F(s). Use the upper sum of the **uncorrected**
tails when F(t) ≥ F(s), the lower sum otherwise. This secant uses
the ordered exact tails even if the rounded entries lose monotonicity.
The independent affine interpolation in frequency remains valid by
the [endpoint lemma](RadiusChords.md#the-endpoint-lemma).
As in the sparse secant proof, halve groups of length at least two
in the L0 band with boundaries 8 and 10 before bounding clipping.

## History variance

For either tail uᵢ the variance charge is uᵢ(1−uᵢ)y/(1−y).
The second factor (1−uᵢ)y/(1−y) decreases with i. For the
one-hit tail bound that factor by y x^(f−1). For the two-hit tail
drop i = 1, which contributes zero, and set j = max(2,f). If
j ≤ b the corresponding bound is

    y x^(j−2) (1+(j−1)y).

These expressions are nonnegative at y = 1 and still dominate the
stipulated zero charge there. Multiply each by the upper affine sum
of its tail over the block. The powers of x are convex and hence
bounded above by their endpoint chords. Apply the
[affine product rule](RadiusChords.md#constructing-the-pairs)
at each multiplication. This bounds the variance sum using the
same block data. The remaining clipping formulas are unchanged.

## Replay

    python radius_slots.py --core --sparse --jump
    python radius_slots.py --rungs --sparse --jump
    python -m unittest test_radius_jump

The [block code](radius_jump.hpp) uses units of 10⁻¹¹. The
[clipping code](radius_groups.hpp) uses the affine product scale
10⁻¹³ and rounds the score inputs outward at 10⁻⁷. The tests compare
the C++ pairs, linear price, cuts and a quadratic clipping bound to
direct rational sums at endpoints and interior points. The proof of
coverage comes from the inequalities and full integer replays.

## Cost and limits

Both full replays include the [auxiliary proofs](RadiusBlocks.md).
Only the main calculations are counted below. An endpoint belongs
to one cell. The two sides of a shared cell use separate tables.

| Main work | L0 | L1 | Total |
|---|---:|---:|---:|
| Accepted intervals across leaves | 12,592 | 9,804 | 22,396 |
| Distinct accepted intervals | 755 | 758 | 1,513 |
| Group evaluations at accepted ends | 4,637,064 | 5,702,932 | 10,339,996 |
| Distinct block joins with sharing | 904,854 | 1,290,538 | 2,195,392 |

The join count takes the union of requested lengths for each
accepted endpoint and closes it under halving. It excludes lengths
zero and one. For comparison, a full table of the maximum length at
each of these endpoints takes 2(755·2200 + 758·6250) = 12,797,000
slot updates. These two operations have different costs. Sharing
requires evaluating all relevant leaves together for each cell.

The [Lean microbenchmark](radius_join_kernel.py) doubles blocks
at 96 frequencies in a single file, using both directions of rounding.
A checksum forces evaluation of all six coordinates in each direction
with `decide +kernel`. With `taskset -c 3 python radius_join_kernel.py`
the local median of three Lean 4.36 type-checking times was 26.8 ms
for zero doublings, 129 ms for six, and 196 ms for twelve.
Subtracting the zero-step control gives 0.147–0.177 ms per doubling.
Applying this rate to the shared join count alone gives **322–390 s**.

This is a planning estimate. General joins can have different inputs,
and the benchmark omits table access, decoding, clipping, all the other
proofs and the competition comparator. Even with perfect sharing the
estimate leaves little room for ten million group evaluations under
the 600-second kernel limit. Reducing the number of groups and the
number of different block lengths is more important than tuning the
halving schedule.

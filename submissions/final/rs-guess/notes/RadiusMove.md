# A middle-layer draw reduction at fixed commitment hash work

The enlarged L1 domain permits **11 draws** with a lower modeled
search workload than the 15/12/9 schedule of [RadiusPredict](RadiusPredict.md).
The 23-window simulation gives a mean of 35,241.44 bytes. This saves
135.50 bytes and leaves 2,473.44 bytes to 32 KiB.

## Marked-list theorem

For each layer take n independent uniform draws from a set of 2⁶⁴
distinct field elements. Labels are distinct polynomial tuples of
degree below k, with m marked matches each to a common table and
distinct locations on the marked support. The labels, marks and
table may depend on the draws. Except on an event of probability
at most 1,559 · 2⁻²⁸⁰ across the three layers, every such list
has size at most the indicated cap.

| Layer | Old n | New n | k | m | Cap | 1−m/n | Draws |
|---|---:|---:|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 12,582,912 | 24,838 | 90,500 | 2⁷⁷ | 99.28077% | 15 |
| L1 | 3,801,088 | 6,029,312 | 1,556 | 7,100 | 2⁷⁷ | 99.88224% | 11 |
| L2 | 2,752,512 | 2,490,368 | 101 | 590 | 2⁷⁶ | 99.97631% | 9 |

**L0 and L2.** Extend the smaller domain with fresh independent
draws up to its old length. Every offending marked list persists
on every extension, by extending the table arbitrarily and marking
no new positions. The distinctness hypothesis concerns only marked
positions. Apply the L0 proof in RadiusPredict and L2 proof in
[RadiusCut](RadiusCut.md), costing 763 and 326 trials respectively.

**L1.** Increasing n needs a new proof. At the old n the marked
error fraction was 99.82768% at 6,550 marks. The larger domain
allows a smaller agreement fraction even with 7,100 marks. Use the
prediction proof with u = 6, ρ = 1.200, ε = .0670, λ = .2001 and
β = .969. In particular (1−1/u)ρ = 1 and every label of the
maximizing sublist has at least k prefix marks. Put x = w/(ρk).
The retained size lower bound N follows from 2⁷⁷(left · m/n)⁶
where left is the lower endpoint of the width range.

| x range | N | Bands | Trials |
|---|---:|---:|---:|
| [1,2] | 402,951 | 27 | 55 |
| [2,18] | 25,788,921 | 28 | 89 |
| [18,30] | 13,705,290,370,046 | 34 | 120 |
| [30,n/m] | 293,751,936,943,729 | 44 | 206 |

The data in `radius_move1.json` use the L1 format of RadiusPredict.
On all 133 bands the directed lower bound on the weighted score
after the 280-bit reserve is positive. Markov's inequality and a
union bound cost 470 · 2⁻²⁸⁰ for L1.

**Duplicates.** For 16 repeated positions choose their indices and
one earlier mate each, at most n³² descriptions. Conditioning on
the draws in order gives probability 2⁻¹⁰²⁴ for these 16 prescribed
equalities. Each new n satisfies n³² ≤ 2⁷⁶⁰, so the repeat cost
is at most 2⁻²⁶⁴ per layer as in [JointPrice](../JointPrice.lean).
The sum of marked-list and repeat costs is below 4 · 2⁻²⁶⁴.
The selector model keeps the existing 20 extra positions per layer.

## Budget and holdout

Use the row and header sizes in [TrialReader](../TrialReader.lean).
With the 32-byte oracle key, a five-byte header and the full row,
the leaf inputs take two Keccak rate blocks on L0 and three on L1
and L2. The internal pair input takes one. With n−1 internal nodes
per tree the modeled number of commitment permutations is

    3 n₀ + 4 n₁ + 4 n₂ − 3 = 71,827,453

for both layouts. The total leaves fall from 21,757,952 to
21,102,592. This count excludes encoding and search work. The
middle tree gains a level, and the changed work distribution can
affect cache behavior, service throughput and verifier time.

The new ticket thresholds are 7,012,276,773,612, 8,053,782,364,865
and 15,803,743,557,004. The minimum sibling widths at the existing
1600/295 split are 230, 230 and 233 bits. The middle draw reduction
saves 256 fixed bytes, leaving 16,568 before siblings. The
[tail calculation](../radius_tail.py) gives a probability below
0.000284 of exceeding 28.3 million trials on mandatory work alone.
Using the two nonce suffixes of 256 and 128 bits and reserving room
for all 26 optional windows on each ticket, the union of mandatory
nonce exhaustion probabilities is below 2.54 · 10⁻³⁵ in the
independent geometric model.

Each horizon uses 100,000 training samples per layer. Report the
mean over the two 50,000-sample holdouts and the larger of their
two 99th percentiles. The reference is the 15/12/9 prediction
schedule with the original domains.

| Schedule | Windows | Mean bytes | Mean trials | Higher p99 trials |
|---|---:|---:|---:|---:|
| Reference | 26 | 35,376.94 | 23.169 M | 28.292 M |
| 15/11/9 | 20 | 35,283.07 | 19.516 M | 25.907 M |
| 15/11/9 | 22 | 35,253.86 | 21.065 M | 27.194 M |
| 15/11/9 | 23 | 35,241.44 | 21.827 M | 27.903 M |
| 15/11/9 | 24 | 35,228.40 | 22.588 M | 28.600 M |
| 15/11/9 | 26 | 35,205.59 | 24.083 M | 30.028 M |

The 23-window horizon is the largest tested that stays under the
reference on both workload measures. No holdout reached 32 KiB.
This is a paper proposal. The timing constraints still require a
native implementation and actual measurements.

## Reproduction

Run in this directory with assertions enabled.

    python radius_blend.py 0 --predict
    python radius_blend.py 1 --move
    python radius_blend.py 2 --cut
    python radius_move.py

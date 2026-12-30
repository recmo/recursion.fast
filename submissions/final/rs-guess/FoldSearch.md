# Joint fold, rate and BEEP search

**Keep 4/4/4 for now.** The reference selector averaged 34,161.12 bytes.
Even granting each layer a full search budget independently and removing
the commitment work cap gives a lower bound of **33,347 bytes on the
mean** in the model below. That leaves 579 bytes to find outside this
catalog or accounting convention. Individual transcripts can be shorter.

The [simplified proof](Radius.md#scope-and-cost) uses the same
geometry and a separate L0 price limit. Run `python fold_trials.py --core`
for that comparison. The following tables retain the search reference.

## Holdouts

Each row uses three committed layers. A block means 131,072 sites.
The rate of each code is its dimension divided by its site count.

| Folds | Columns | Blocks | Dimensions | Draws | Terminal coefficients | Mean bytes | Change from 34,161 |
|---|---|---|---|---|---:|---:|---:|
| 4/4/4 | 14/16/16 | 96/46/19 | 24838/1556/101 | 14/11/9 | 97 | 34,161.12 | +0.12 |
| 4/5/3 | 14/17/8 | 96/41/32 | 24838/1468/187 | 14/11/11 | 183 | 35,819.78 | +1,658.78 |
| 4/5/3 | 14/19/8 | 94/38/38 | 24838/1316/168 | 14/11/9 | 164 | 35,391.54 | +1,230.54 |

All use 62,500 and 5,600 marks with 77 list bits on the first two layers.
The final layers use (marks, bits) of (510,76), (3260,76) and (1350,71).
In the last row, the smaller dimension lets us use the ordinary
dimension-171 estimate inside the order-eight proof. Relative to the
reference it saves 624 bytes of opened rows, spends 1,072 more bytes
on the terminal polynomial and 48 more on probes and folds. The rest
of the increase comes from paths.

[fold_trials.py](fold_trials.py) tries zero to two extra live probes
above the necessary minimum independently at each fold, retaining
nondecreasing counts and at least nine at the terminal fold. It proposes
a common seed price per layer and individual cuts by continuous
minimization, checks the reserve as a rational and chooses a cheapest
byte profile with total group prices at most 900,000 per layer.
The reference uses 6,7,8,9 throughout. Both alternatives use 6,7,8,9
then 6,7,8,9,10 then 6,7,9. Two new samples enter at the final fold.
Repricing the reference first layer gives total prices 437,893,
337,036 and 250,643 at 976, 992 and 1,008 bytes. Extra probes can
buy substantial work savings even when they fail to save a draw.

Train on 100,000 samples with seed 401, 25 windows of 2²⁰ trials,
price zero and a 400-byte bonus below 35,814. Hold out seeds 571019
and 820173 with 200,000 samples each for the reference and 100,000
each for the alternatives. None fell below 32,768 bytes.

| Columns | Fixed plus rows | Mean trials | Upper probability over 28.3M | Upper nonce exhaustion |
|---|---:|---:|---:|---:|
| 14/16/16 | 16,344 | 26.739 M | 0.194% | 8.0e−17 |
| 14/17/8 | 17,016 | 26.697 M | 0.104% | 2.0e−29 |
| 14/19/8 | 16,840 | 26.753 M | 0.516% | 4.2e−34 |

In the independent geometric model, split on no optional window or
the layer of the last optional window. Charge the mandatory tail plus
the remaining mandatory suffix tail after the latest permitted window
in each layer, using [directed rounding](radius_tail.py). Reserve 26
windows on ticket fields before bounding exhaustion in 384 nonce bits.

Each layout costs 71,827,453 commitment permutations. A width w tree
uses n(2 + floor((37+16w)/136)) − 1. All have 12 folds, but the
alternatives have longer terminal evaluations and the first adds two
path draws. These work screens cannot certify the 64 ms verifier or
20 s secure-step limits. Keep the existing timing margins and require
a native timing check before adopting any change. The alternative
switch padding, probe updates and challenge allocation are model
assumptions. No verifier, prover or Lean changes are proposed.

## Search space and accounting

Start with [346,112 coefficients](Placement14.md). For width w from
2 to 64 let f = ceil(log₂ w), low = ceil(length/w) and k = low + 6
initially or low + 4 thereafter. Carry low into the next layer.
Increasing padding can only increase the minimum dimension, required
samples and terminal length, so the lower screen drops alignment.
Take one through four committed layers and 1 through 28 draws per layer.
Allow each domain to shrink independently in whole blocks, by extending
the sample with unused independent sites in the proof. Smaller dimensions
follow by zero extension.

The [catalog](fold_search.py) records dimension, maximum blocks, required
marks and list exponent. Sources include [Columns](Columns.md),
[Step](notes/RadiusStep.md), [Transfer](RadiusTransfer.md),
[Predict](notes/RadiusPredict.md), [Radius](Radius.md),
[Middle](RadiusMiddle.md) on both 40 and 41 blocks, [Ripple](notes/RadiusRipple.md) and
[Shorten](RadiusShorten.md), including the eight-mark extension at
dimensions 93 and 101. Use the ordinary bounds at the **reduced**
dimensions in [Slopes](notes/RadiusSlopes.md),
[JetGlobal](notes/RadiusJetGlobal.md) and [JetCounts](RadiusJetCounts.md). Include the six [short-list bounds](RadiusOverlap.md#3-short-polynomials-with-129-more-marks-than-coefficients) and the dimension-13 transfer.
This uses the ordinary list proof before coefficient splitting.
Ordinary agreement at the original dimension would not imply jet
agreement. The screen does not assume the open 13/10/8 list bounds.

For cumulative live samples s₀,…,s_{f−1}, charge per layer

    96 + 16(4f + Σ sⱼ + s_{f−1}) + 16q(w − [last]) + path bytes.

This counts a root, high terms, fold messages, live updates and targets
following [TrialReader](TrialReader.lean). Add 16 times the terminal
length (at least nine) and 3,752 common bytes. The latter is the
[8,232-byte reference](notes/RadiusExceptional.md) less three
976-byte layers and 97 coefficients. Keep the common front, nonce
space and nine-coefficient recovery fixed even when changing depth.
The lower screen grants recovery even if a profile lacks nine probes.
Different recovery rules, front compression, alternate trees and new
list proofs fall outside the result.

## A lower bound independent of the stopping policy

[fold_border.py](fold_border.py) uses integers. Assume fresh independent
trials, a mandatory tail at most 1% beyond T = 28,300,000 and at most
T expected attempts **per layer**. The expectation assumption is separate
from the tail constraint. A mandatory geometric success probability must
exceed 1/6,200,000 since even that probability leaves more than 1%
unfinished at T. Write U = 2⁶⁴, R = 2⁴⁰ and A = marks + 16 + f. Use the
current ticket and grade convention with bank split 1600/295.

    t/U ≤ 1895 / (2¹³⁹ (A ceil(R/n)/R)^q).

Hence A/n < 1/8 by 1895 · 6200000 · 8²⁸ < 2¹³⁹. Allow the
[shortening lemma](RadiusShorten.md) to raise dimension by h and marks
from m to m+h. Its list multiplier is at least (n/(m+h))^h, so charge
at least 3h extra bits. The cap of 200 and minimum source exponent
17 imply h ≤ 61. As every domain has at least 2¹⁷ sites, we can
charge h times max(3, floor(log₂(2¹⁷/(m+61)))). This implies h ≤ 45
for every row. Rows below 65 list bits have m ≤ 139 and cost at
least nine bits per additional dimension. For ticket probability use m+17
even after shortening. For grades use m+45+22, zero ticket and the
first possible draw count. Indeed the mean term in [grades](grades.py)
increases with q and decreases with A, and the retrospective term
increases with the ticket. Keep the 229-bit floor. These relaxations
may combine mutually incompatible prices.

For the [BEEP reserve](RadiusBEEP.md) put Q = 2¹²⁸. Every seed price
g and cut price c+2 is at most 2²³ by the same geometric constraint
and the threshold numerator 1895 · 2⁵³. Keep the conflict constraint
112s₀ ≥ 2(b+20)+256 for b list bits. In the reserve ratio the jth term is

    Q²(Q²−1)(Q²−2) 2^(3b) (k+f−1−j)^sⱼ Q^(j+1)
    / (t' (t'−1)(t'−2Q) Q^sⱼ ∏_{i=0}^j gᵢ),   t' = (cⱼ+2)Q.

Bound the first three factors below by Q⁶/2 together and each price
above by 2²³. Each term alone must be at most one, giving

    2^(3b+105(4+j)−1) (k+f−1−j)^sⱼ ≤ Q^sⱼ.

Taking successive least nondecreasing solutions permits independently
priced folds, skipped additions and multiple additions.

For the ranked tree let Zᵢ sum 2^(−path bits/360) over ordered i-tuples
of leaves including repeats. At a leaf Zᵢ = 1 for i ≥ 1. For child
sums L,R and sibling grade g the recurrence is

    Zᵢ = 2^(−g/360)(Lᵢ+Rᵢ) + Σ_{0<j<i} binom(i,j) Lⱼ R_{i−j}.

The first term opens only one side. The other terms partition draw
indices between children. Place deeper leaves first as in
[stopping.costs](stopping.py). Round factors and sums up at scale 2⁶⁴.
The selected transform is at most the sum over successful attempts.
Condition on reaching each attempt before drawing it. Each tuple has
probability at most (ceil(R/n)/R)^q, independently of its ticket. Thus
for selected path bytes X, including byte rounding,

    E[2^(−X/45)] ≤ T (t/U) (ceil(R/n)/R)^q Z_q = H.
    E[X] ≥ −45 log₂ H.

The second line follows by Jensen. Round down by comparing integer
45th powers with powers of two. Minimize each layer over catalog rows,
domains and q, then minimize layer cost plus continuation cost over w.
The continuation depends only on remaining depth and low length.
The integer screen drops the tree budget entirely.

| Layers | Best relaxed folds | Lower mean bytes |
|---:|---|---:|
| 1 | 6 | 111,503 |
| 2 | 5/5 | 34,977 |
| 3 | 4/4/4 | 33,347 |
| 4 | 4/4/4/2 | 37,009 |

Restricting to 4/5/3 gives 34,203 bytes, 5/4/3 gives 34,299 and
5/6 gives 35,201. Traces print source marks and bits before relaxation.
The minimizing three-layer widths 14/16/16 receive full recovery
with only eight live probes at the end. These traces need not be realizable.

[fold_search.py](fold_search.py) separately ranks schedules with a
548-block permutation budget, nominal 20-position allowances and
unshortened rows. It uses floating exponential moments at 0.015 per
byte and pools T attempts across layers via the arithmetic-geometric
mean inequality. Its optimistic scores are 33,611 for 4/4/4, 34,513 for
4/5/3 and 34,872 for 5/4/3. Use these only for ranking.

Reducing every catalog mark threshold hypothetically by 10%, 15%,
20% and 25% gives integer floors of 33,117, 32,991, 32,860 and 32,718.
Only the last screen leaves room for the target. It gives no feasible
construction. Further work should focus on a new ordinary list bound
or reducing fixed transcript bytes.

## Reproduction

From this directory in the development shell with NumPy available run

    python fold_search.py
    python fold_border.py
    python fold_trials.py
    python -m unittest test_fold_search test_joint test_radius_slots

# Trading initial BEEP samples for larger lists

See the [joint search](FoldSearch.md) for independently varied per-fold sample counts and alternative folding schedules.

Use the [13/10/8 domains](notes/RadiusExceptional.md) at 45,000,
3,180 and 230 marks. Keep the three fresh samples per layer, adding
initial samples only. This changes the list sizes worth targeting.
The [unrestricted bounds on these domains](RadiusTransfer.md)
reach 66,160, 5,600 and [497 marks](RadiusShorten.md) with the 1/0/1 plan.
The [1/1/1 plan](RadiusMiddle.md) reduces L1 to 5,450 marks at 101
bits. Its original pricing uses 107 bits. Both plans still need 14/11/9 draws in the budget model.
The smaller target mark counts and implementation remain open.

## Price of a list bit

Write Q = 2¹²⁸ for the BEEP field size, k for the polynomial
dimension, b for the list exponent and e for extra initial samples.
The sample counts at folds j = 0,1,2,3 become 6+e+j.
In [ProbePath.mass](../packed674/PackedBEEPProbes.lean) each fold
contributes a term proportional to

    2^(3b) ((k+3−j)/Q)^(6+e+j).

The omitted factors depend on the seed and cuts. They cancel in a
comparison at the same prices. Thus adding one initial sample and
raising b by h preserves the reserve whenever 2^(3h)(k+3) ≤ Q.
This gives **37, 39, 40 bits** respectively, without changing prices
for the seed or four folds. A second L2 sample gives another 40 bits.
The [exact model](joint.py) also permits repricing. It uses a floating
estimate to propose prices and rational arithmetic to check the full
reserve, including the 2⁻²⁵⁶ conflict allowance.

For that allowance, at most 20 redundant positions give at most 2²⁰
representative choices by the product bound used in
[Charts.bound](../lean/PackedBundle0333.lean). The initial candidate
union therefore has at most 2^(b+20) entries. As in
[conflict_count](../lean/ColumnCandidates.lean), each distinct pair
collides on a uniform sample with probability at most 2¹⁶/Q.
The checker requires 2(b+20)+256 ≤ 112(6+e). The existing specializations
of the chart and conflict lemmas would need to be updated.

[trialSeed and trialFolds](TrialReader.lean) charge one 16-byte target
and four 16-byte updates per extra initial sample. Its point and four
axes need five extra challenge draws. The first two layers also add e
to the [switch price](../packed674/PackedBEEPBatch.lean) of 9 plus
the row count. The model charges **80 bytes per sample** and keeps
the existing nine-coefficient terminal recovery. It assumes the same
packing overhead, grade schedule and commitment work. It checks the
384 nonce bits in their existing suffix groups and reserves the full
optional search space before testing exhaustion.

## Conditional selector estimates

Run `python radius_budget.py --beep`. Each plan trains on 100,000
samples with seed 401, 14 windows, price 5 and target bonus 2,000.
The table averages two 200,000-sample holdouts with seeds 917243 and
648137. The last column is the fraction above 28.3 million trials.
The three entries in each of the first two columns are in layer order.

| Extra samples | List exponents | Mean bytes | Below 32 KiB | Mean trials | Above budget |
|---|---|---:|---:|---:|---:|
| 0/0/0 | 77/77/76 | 32,556.67 | 84.14% | 15.76 M | 0.770% |
| 0/0/1 | 77/77/116 | 32,631.98 | 73.23% | 16.05 M | 0.921% |
| 1/0/0 | 112/83/81 | 32,628.83 | 73.75% | 15.98 M | 0.905% |
| 1/1/0 | 112/115/81 | 32,706.29 | 61.86% | 16.08 M | 0.918% |
| 1/0/1 | 112/83/116 | 32,707.04 | 61.68% | 16.13 M | 0.963% |
| 0/0/2 | 77/77/156 | 32,710.53 | 61.05% | 16.20 M | 0.971% |
| 1/1/1 | 106/110/110 | 32,780.79 | 47.00% | 16.53 M | 1.134% |

The [two-derivative bound](RadiusColors.md) reaches the first row's
caps on all three layers under its mark and derivative conditions.
It allows two choices at each site and a small set of exceptions.
The [pair test](RadiusPairs.md) also quantifies the benefit of one extra
initial L2 sample. At 116 bits the allowed excess in the second factorial
moment rises from 1.5% to 2.83% with complete classification. A second
sample permits 4.16% at 156 bits.

The 1/0/1 plan gives room for a simpler [L2 proof](RadiusSlopeL2.md#larger-lists)
while raising the L0 cap. L1 gains six bits by repricing alone.
The [finite subfield bounds](RadiusBinary.md) cover this plan for
lists of restricted affine dimension, with arbitrary mark frequencies.
On L2 the [mean intersection bound](RadiusOverlap.md) also excludes
lists with at least 88.7 shared marks on average at any rank.
With 156 bits the cutoff drops to 83.8. The [affine rank
bound](RadiusOrder.md) covers ranks 28/21/12 for the 1/0/1 plan,
27/26/11 for 1/1/1 and 21/19/15 for 0/0/2.
The [local expansion tests](RadiusJetCounts.md) apply to dispersed
samples and give additional whole-list restrictions on all layers.
With 0/0/2 the L2 test can handle affine corrections in the evaluation
variable. Neither option guarantees 32 KiB on every stream. These
are simulations of selector work. Verifier and secure replay time,
the extra challenge windows, extractor offsets, and the complete
Lean certificate have not been tested for these layouts.

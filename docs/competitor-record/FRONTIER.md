# Can ArthurOstapenko’s #674 produce another size record?

See the [packed BEEP follow-up](PACKING.md) for a smaller candidate that also converts L0.

**A new minimum looks plausible if the two BEEP transitions fit the byte budget.** Test the transitions before porting the whole prover. The proposed median is **48,260 B**. Another 256 B for framing and transition data still leaves a modeled 91% chance of beating the record. Another 512 B makes the outcome close to a coin flip.

The [Yukon snapshot](https://api.yukon.org/api/benchmarks/890ac3a9-1aea-4ee5-9320-987aaa7072e3/submissions) has 464 accepted entries. Sorting by timed seconds and retaining successive record lows in bytes gives [seven points](pareto.csv). Their product is monotone in those two dimensions. [#901](https://github.com/Layr-Labs/recursion.fast/pull/901) sets the size endpoint at 48,786 B in 14.811 s. [#674](https://github.com/Layr-Labs/recursion.fast/pull/674) took 18.970 s through step 15 alone. Holding those steps fixed requires **48,785 B or fewer**. This is a size play. The earlier full-width estimate of 49,626 B would be dominated.

## Candidate

Keep #674’s 16 Leaf4 and 14 Pure4 proofs and its packed terminal L0. Reuse numerical witnesses from the checkout only as a screen for changing the two later commitments. See the [baseline profile and byte accounting](README.md).

| Terminal | K | Domain | Rate | Folds | Queries | Sibling bytes from root |
|---|---:|---|---:|---:|---:|---|
| L0 | 32,768 | structured 2²⁵ | 1/1024 | 6 | 22 | 14 × 31, 2 × 30, 9 × 29 |
| L1 | 2,048 | random RS 2²² | 1/2048 | 4 | 14 | 22 × 32 |
| L2 | 128 | random RS 2²¹ | 1/16384 | 4 | 10 | 21 × 32 |

[Repricing the bands](bands.py) changes the earlier 17-bit assumption. Holding the checkout’s trial grids and weights fixed gives minimum passing agreement counts of 16,802 and 1,064. Use 16,900 and 1,070 with 19 and 21 position grind bits. The script checks the integer budgets, scalar margin, retention, pruning inequality and illustrative position bound with 18 extra points. L2 needs loss 114/1000 for this screen because the smaller degree raises the scalar margin above 110/1000. These are sufficient numerical tests for selected inequalities only. The 14 late points within the 18 remain an assumption.

The [competitor’s 120-bit branch](https://github.com/Layr-Labs/recursion.fast/blob/ce3abc6515a8e818858b22dbd99c5a7c0316f843/submissions/final/lean/Lvm6Params17BS.lean#L229-L379) has 12/2/11 depths at widths 31/30/29. Moving two depths to 31 B costs about 88 B and drops the ambiguity allowance from 120,794 to 30,170. At effective agreement 1,085,283 the revised threshold is 30,543,581,004,106 out of 2⁶⁴. Expected trials fall from 3.53 million to 604 thousand. We retain the stricter numerator 1,895 implied by the published threshold table. The source definitions give 2,047 − 152 = 1,895 despite comments saying 1,983. The numerical screen checks the ambiguity factor and retroactive load bounds at the shorter widths. Full 32-byte later levels need a separate case in the mixed proof.

## Size and replay sensitivity

For each level in sequence, try nonces in increasing order and retain the shortest encoded path set among the specified number of passing draws, breaking ties by nonce. Bind that choice before proceeding. Only the chosen nonce is transmitted. This assumes independent random-oracle draws and that the verifier permits any valid nonce. The [distribution model](frontier.py) recursively splits uniform positions between binary subtrees and counts one sibling at each unary node. It charges 9,638 fixed bytes, 2 × 592 B of net BEEP data and 46 full 256-byte rows, including repeated positions. It takes no credit for recovering the last lane.

| Passing draws L0/L1/L2 | Mean B | Median B | p95 B | Beat #901 | With 256 B extra | Search p95 |
|---|---:|---:|---:|---:|---:|---:|
| 1/1/1 | 48,753 | 48,766 | 49,171 | 51.7% | 19.5% | 0.396 s |
| 4/3/1 | 48,427 | 48,448 | 48,797 | 94.4% | 64.6% | 0.694 s |
| **8/4/2** | **48,241** | **48,260** | **48,581** | **99.7%** | **90.8%** | **1.116 s** |

The 8/4/2 case tolerates **204 B** of extra data at the modeled 95th percentile. The 12/2/11 width schedule with the same search gives a smaller median of 48,172 B but costs 4.12 s at p95. That would overshoot the secure target.

The [local service measurements](search-rates.csv) used the same eight CPUs as the baseline. For 50,000 seeded trials the model approximates rare geometric waiting times by exponentials using 136/136/40-byte requests. It charges all three searches on top of the old grinds. It omits batching waste, passing-draw continuation work, selection and new transcript costs. The 1.116 s is a search percentile at fixed median throughput. Adding it to the earlier half-credit secure estimate gives **14.22 s** against 15 s, leaving 0.78 s. At 1.5× added encoder and coordinate costs the same calculation gives **15.16 s**. Neither estimates an end-to-end percentile. The old timed final step plus the two encoders alone gives 7.16 s, or 26.13 s for the stream before search and savings.

## Deciding experiment

The existing post-opening batching check multiplies the number of claims by the next list bound. Plugging in 2⁶⁶ or 2⁷⁰ makes even threshold one impossible with a 64-bit draw. Prove uniqueness before batching using four of the six samples, following [unique_passing](../../submissions/final/lean/BalancedProof1.lean#L743). Check transcript order, affine folds, late points, field embeddings, log-cap accounting and extractor costs. Serialize both transitions and count all new fields against the 204 B margin. If they fit, measure secure step 16 over fresh streams. A validated entry also needs current Lean certification and replay. The original verifier and kernel replay already exceed the optional 75% targets of 48 ms and 450 s at 58.483 ms and 587.3 s.

Run `python3 docs/competitor-record/frontier.py` from the repository root in the Nix shell. It reads the checkout’s Solution.lean and the saved measurements. To refresh search timings, use [measure.py](measure.py) with sizes [40, 72, 136] and a one-place rotation per trial.

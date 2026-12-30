# Recovering agreement at fixed list caps

Keep the [wide proof](RadiusWide.md), site counts and list caps. Lowering
the required agreement means a stronger list bound. The opt-in
`--recovered` profile recovers 1,000 of the 2,800 added marks on L0 and
100 of 220 on L1. The repeated-site allowance stays at 20.

| Layer | Wide | Recovered | Required fraction | List cap |
|---|---:|---:|---:|---:|
| L0 | 70,000 | 69,000 | 0.54836% | 2⁸⁰ |
| L1 | 6,100 | 6,000 | 0.09951% | 2⁷⁷ |
| L2 | 590 | 590 | unchanged | 2⁷⁶ |

## Certificate

Start with the coarse trees. At each prospective leaf, pool the
descendant trials, remove coefficients for unavailable cuts and solve
for nonnegative weights on a sampled frequency grid. Try dropping
low-weight trials and merging groups within dyadic ranges. Retain the
split when the parent has insufficient margin. The resulting
[L0](radius_recovered0.jsonl.gz) and [L1](radius_recovered1.jsonl.gz)
files contain candidate witnesses. The sampled margins play no role in
the proof. The checker recomputes shortening prices, proves the shared
clipping chords and checks both endpoints on the entire cover.

| Layer | Leaves | Main trials | Groups | Assigned intervals | Squares before endpoint expansion |
|---|---:|---:|---:|---:|---:|
| L0 | 177 | 292 | 4,127 | 12,463 | 602,973 |
| L1 | 119 | 233 | 4,038 | 9,545 | 722,482 |
| Total | 296 | 525 | 8,165 | 22,008 | 1,325,455 |

The unchanged auxiliary trials contribute 334 and 124. Keeping the L2
allowance of 326 gives (626 + 357 + 326) · 2⁻²⁸⁰ =
**1,309 · 2⁻²⁸⁰**, up from 1,267 · 2⁻²⁸⁰. The uniform-array
hypotheses and the 19-block L2 restriction stay unchanged.

## Refitting the same agreement thresholds

The `--refit` profile keeps the site counts, list caps, agreement thresholds
and repetition allowance above. The [first](radius_refit0.jsonl.gz) and
[second](radius_refit1.jsonl.gz) witness files replace the trees for the
two main layers. They are inputs to the proof generator.

| Layer | Leaves | Main trials | Groups | Assigned intervals | Squares before endpoint expansion |
|---|---:|---:|---:|---:|---:|
| L0 | 109 | 193 | 2,789 | 5,852 | 316,552 |
| L1 | 87 | 170 | 3,049 | 4,989 | 407,238 |
| Total | 196 | 363 | 5,838 | 10,841 | 723,790 |

At a candidate parent, keep only the constraints available before the
split. Solve for a mixture of descendant trials on sampled frequencies.
The dual weights on frequencies identify where this mixture is weakest.
Fit new nonnegative corrections to reduce the weighted squared residuals
there. Add those trial variants to the mixture and repeat. For variants
of one trial, average their corrections by their mixture weights. The
square of the maximum of zero and two affine functions is convex in
the corrections, so averaging cannot increase the weighted penalty
before rounding. Prune small coefficients, round and check the resulting
integers. All search steps are outside the trusted argument.

The [grid search](radius_greedy.cpp) proposes consecutive intervals
separately for each leaf. [Lean](RadiusGreedy.lean) checks both endpoints
and joins adjacent closed intervals from zero to one. No monotonicity of
the search predicate is assumed. The [generator](radius_literal.py)
supplies the constant coefficients once per leaf. Lean checks their
equality to the original computation by reduction. The
[constructors](RadiusLiteralFast.lean) carry both the data and an
evaluation function with a proof that it computes the same score.
[Vector computation](RadiusBridgeVector.lean) uses natural-number
operations for the directed logarithms and cuts.

The evaluator reads each nonzero dual coefficient at its original
index and skips zeros. The theorem `dualFrom_eq` equates this sum to
the recursive definition on a shifted vector. Each kernel decision
covers at most six intervals. For a leaf with g groups the batch size
is further limited to max(1, ⌊144/g⌋) when g is positive. Splitting
large reductions this way bounds the work of one decision. The
coverage proof joins the batches at their common endpoints.

The [L2 proof](RadiusL2Groups.md) now uses 143 trials in 41 bands.
Keeping the public L2 allowance of 326 gives the combined bound
(334 + 193 + 124 + 170 + 326) · 2⁻²⁸⁰ = **1,147 · 2⁻²⁸⁰**.

## Local replay of the refitted proof

The [proxy](RadiusReplay.lean) loads the common imports once, then
replays every declaration in the 467 modules reachable from
`RadiusCombined.list_probability` with Lean 4.36 on one performance
core of the local i5-14500. This measures the research theorem alone.
The competition comparator also needs the existing verifier certificate
and exports. The local timing leaves those costs unmeasured.

| Kernel replay | Original batches on refitted trees | Smaller batches and sparse dual sum |
|---|---:|---:|
| L0 interval modules | 208.597 s | 157.658 s |
| L1 interval modules | 261.123 s | 188.368 s |
| Remaining modules and overhead | 95.870 s | 90.476 s |
| Total | 565.590 s | **436.502 s** |

Both runs used the same witnesses and interval boundaries. The second
run left **163.498 seconds** against 600 seconds. Its wall time including
startup and import loading was 437.837 seconds.

The incremental build took 162.227 seconds with five workers, compiling
56 modules and reusing 411 whose source and transitive imports were
unchanged. The theorem uses only `propext`, `Classical.choice` and
`Quot.sound`. The source rule found no issues in 495 generated files.
The reachable sources total 5,652,353 bytes. Adding the existing
479 Lean files would leave 78 files and 4,868,665 bytes under the
source limits.

## Original recovered build before the replay changes

A fresh eight-worker build of the 526 modules reachable from
`RadiusCombined.list_probability` took **958.262 seconds** on the
local i5-14500 with Mathlib prebuilt. The theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`. The two warnings
about exponent 280 are from the simplifier leaving large powers
unevaluated. The source rule found no issues in all 552 generated
modules. Only the reachable modules (4,332,250 bytes) would be
needed for integration. Alongside the existing 479 files this
leaves 19 files and 6,188,768 bytes under the Lean source limits.

The standalone build leaves **241.738 seconds** against 1,200 seconds.
For comparison, the wide run took 845.742 seconds in two consecutive
stages. This run scheduled all three layers together and overlapped
the beginning of the build with independent numerical checks. The
112.52-second difference is indicative. Neither timing includes the
existing verifier certificate, source generation or kernel replay.
The 600-second comparator was a blocker for that profile. The wide sample
extrapolated to over 3,200 seconds, and the recovered profile requires
24.7% more squares. No full comparator run was made.

## Transcript model

Retain 15/11/9 draws, the same code rates, list caps, live counts and
4/4/4 folding. The [holdout](fold_trials.py) uses 28.3 million trials
and the same two seeds as the wide run. The search-risk bound is
0.012702% rounded up and nonce exhaustion is below 2.14 · 10⁻²².

| Seed | Streams | Wide mean bytes | Recovered mean bytes | Recovered p99 bytes | Recovered p99 work |
|---|---:|---:|---:|---:|---:|
| 571019 | 200,000 | 34,877.42 | 34,846.73 | 35,409 | 27,252,430 |
| 820173 | 200,000 | 34,876.27 | 34,847.25 | 35,409 | 27,252,494 |

The pooled mean is **34,846.99 bytes**, saving 29.86 bytes over wide.
No holdout was below 32 KiB. These work counts do not measure verifier
or secure-step time. This profile retains the extra L0 draw. Even the
more ambitious 67,200/6,000 combination with 14/11/9 draws gave a
1.003% search-risk bound, just above the model's 1% threshold.

## Reproduce

From this directory in the development shell, with the search
dependencies and built Mathlib checkout, run the refitted proof and
the single-threaded kernel replay with

    python radius_greedy.py --core --refit --incidence /tmp/refit69000.json
    python radius_greedy.py --rungs --refit --incidence /tmp/refit6000.json
    python radius_local.py ../../../.lake/fastcert --refit --pair-rows --scalar-tables --l2-tables --incidence /tmp/refit69000.json /tmp/refit6000.json --jobs 8 --replay

To use the original recovered trees and the same transcript model, run

    python radius_slots.py --core --recovered --incidence /tmp/core-recovered.json
    python radius_slots.py --rungs --recovered --incidence /tmp/rungs-recovered.json
    python radius_local.py ../../../.lake/fastcert --recovered --pair-rows --scalar-tables --l2-tables --incidence /tmp/core-recovered.json /tmp/rungs-recovered.json --jobs 8
    python fold_trials.py --recovered

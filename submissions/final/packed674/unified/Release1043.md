# Unified WHIR release for [#1043](https://github.com/Layr-Labs/recursion.fast/pull/1043)

Yukon submission `badaff68-5f73-435d-8269-eac807c2751b` uses the 130,000-agreement
profile, 17/11/9 openings and 223 adaptive search chunks. All 491 file hashes
in the [validation tree](https://github.com/Layr-Labs/recursion.fast/tree/021ef804836d050019ed418369abe8f5ee8a2a3d/submissions/final)
matched the [regenerated upload](README.md). Its deterministic local archive
is 23,694,430 bytes, SHA-256 `36dc3371206a26fa01a66a25799a7b96bc8a0d6ce401793870cb119553506b9c`.
Yukon repacks these files for transport.

## Full CPU bundle, local run

The first clean build included two extra CPU variants. It exceeded the
25 MiB compressed upload limit. The submitted build retains all 483 Lean
files and the claim, omits v4p and uses the PCLMULQDQ terminal on both
v2 and v4. The following measurements belong to the full bundle on a
Core i5-14500. Projections use [ratios.csv](../ratios.csv) independently
for each row. They do not predict the official score.

| Component | Local | Projected | Cap | Projected margin |
|---|---:|---:|---:|---:|
| Lean cold build (s) | 1048.4 | 859.688 | 1200 | 340.312 |
| Kernel replay (s) | 421.4 | 539.392 | 600 | 60.608 |
| Gate (s) | 74.5 | 81.205 | 120 | 38.795 |
| Badge build (s) | 101.7 | 125.091 | 180 | 54.909 |
| CPU 0 verifier (ms) | 36.654 | 52.415 | 64 | 11.585 |
| Timed steps 1–15, max (s) | 175.172 | 0.718 | 20 | 19.282 |
| Secure steps 1–15, max (s) | 174.744 | 2.621 | 20 | 17.379 |
| Timed final (s) | 502.358 | 10.550 | 20 | 9.450 |
| Secure final (s) | 428.901 | 15.012 | 20 | 4.988 |
| Timed total (s) | 3037.029 | 15.793 | | |
| Secure total (s) | 2945.540 | 47.718 | | |

All 16 files matched across passes, with 31 signatures, 31 replays,
zero refusals and zero mismatches. The largest proof was the step-15
checkpoint at 609,160 bytes, leaving 439,416 bytes under the cap.
The 39,901-byte terminal proof saved 3,740 bytes over the joint baseline
and 3,400 over packed. Its 1,109 queries and signature bring the file to
177,807 bytes, SHA-256 `06060a07c202e97f933accd9da260efd7a9c8c1f2f770bb586458d4ec5861963`.
The opening audit found 8,961, 6,446 and 4,974 sibling bytes plus 19,520
fixed bytes. The sample is 1,059 bytes below 40 KiB. Size varies by key.

The three fresh CPU 0 checks took 38.311, 36.654 and 35.806 ms.
Warm-up took at most 7.981 s against 16 s. The badge rejected both
statement canaries and a flipped opening bit. Maximum request startup
was 3.417 s against 10 s. Sampled resident memory peaked at 4,357,976 KiB
for the prover and 67,368 KiB for the service. These are process samples.
Only the runner enforces the full cgroup and stream limits.

The checked claim sets knowledge error to 2⁻¹²⁸, completeness error to zero,
qV to 16,384 and fuel to 2⁴⁸ + 8,192t. See the [extraction and layout
notes](README.md) for the machine bounds, [terminal measurements](terminal/README.md)
for the 21-bit stack and [domain analysis](sparse/SharedDomains.md) for why
the release keeps independent layer domains.

On CPU 19 the same proof took 57.887, 58.886 and 58.038 ms. Its
82.995 ms projection misses the cap by 18.995 ms. Warm-up stayed below
11.772 s. Both sets of negative checks passed. The badge peaked at
924,408 KiB sampled RSS. CPU 0 is the core used for the earlier comparisons.

The certified badge separately accepted the signed 258,655-byte C,
350,431-byte D and 613,952-byte A under the 16-step stream key. It rejected
a wrong statement and a modified child. The terminal program verifies one
private signed packet for both statements through
[the replay theorem](TerminalAcceptance.lean). A separate shortened-stream
fixture provided a directly observable 450,199-byte signed packet for
the two projection tests. The certified badge accepted that packet for
A and B and rejected F and both modified arguments. The full terminal run
only exports F.

## Official result and correction

[Yukon rejected the entry on timed step 16](https://github.com/Layr-Labs/recursion.fast/actions/runs/51533019966).
The [diagnostic archive](https://nightly.link/Layr-Labs/recursion.fast/actions/runs/51533019966/benchmark-diagnostics-final.zip)
records successful certification. Build, comparator, gate and badge took
754.6, 566.9, 83.3 and 126.4 seconds, leaving 445.4, 33.1, 36.7 and 53.6
seconds. Setup selected v4 in 17.590 s. The first 15 requests totaled
18.428 s, with a 1.341 s maximum. The checkpoint was 613,952 bytes signed.
The oracle signed 30 traces and refused none. Step 16 did not finish in
20 s. No official secure replay, proof size, verifier time or score exists.

The accelerated terminal in this release still targeted x86-64-v2 with
PCLMULQDQ. Its four workers used scalar Keccak. The local timed opening
search took 469.456 s of 502.358 s. Applying a whole-step factor from a
different search budget substantially understated that cost. The official
service calibration was 19,076,155 calls/s at 64 bytes. At that rate the
223-chunk nominal budget alone would require about 392 s in secure replay.
The old first-eligible schedule would still require an expected 1.036
billion calls (54 s). These are estimates for the secure service, which
was never reached. The timeout does not identify a precise timed subphase.

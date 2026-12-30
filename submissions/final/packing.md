# Tagged terminal encoding

The baseline is ddd6380. I fetched refs/pull/{1271,1291,1327}/head
from Layr-Labs/recursion.fast into a separate Git database and compared
2751660b, a377225a and 007d7292. The Lean packing, recovery and resource
proofs are adapted from odinfree's #1327. The writer is implemented here
against #1291's original transport. Keep the 26-window selector.

## Baseline reproduction

Use the repository Nix shell (Lean 4.36.0, Rust 1.99.0) with NumPy and
SciPy. In a clean checkout of ddd6380, use the packed release as
PACKED674_STAGE and matrix.bin with SHA-256
`ae43231f6a3f2b7a933ab32be8e70c3f64b3ebb3a8d23b11d3c6ccb5d608760d`.
The local cache had already instrumented transcript.rs, so I removed
its three logical_probes lines in a scratch copy before staging.

```sh
f=submissions/final
python3 -B "$f/rs-guess/internal/package.py" --split 1600 "$entry/lean"
export TERMINAL_COLUMNS=14 TERMINAL_DRAWS=15-12-9-private-1600
export TERMINAL_HORIZON=26 REUSE_RECURSIVE=1
bash "$f/packed674/unified/terminal/package-native.sh" "$build" "$matrix" "$entry"
(cd "$entry" && sha256sum lean/*.lean prover/*.s claim.json | sha256sum)
```

Use the unchanged claim.json from submissions/final, checked against
PrivateSolution.declared. All 636 Lean modules, seven assembly inputs
and the claim match #1291. The manifest digest in both trees is
`e6e5f9f8beede7adcc418b82dfba1df49b29f9f7b769661204c952e090258ada`.
The Ubuntu static libm linker script referenced absent absolute paths
after the assembly was emitted.

## Wire offsets

Offsets are zero-based in the proof, excluding its file length.
The writer runs after recover9 and removal of the 96-byte header.
Front bytes 0 and 7 identify the format. Bytes [8,3688) contain 230 field
elements. The nonce stream occupies [1,7) followed by [3688,3767).
Byte 3767 was zero. Inserting the header translates 3767 to 3863 and
[4824,4840) to [4920,4936) in the Lean reader. The latter is the
16-byte high coefficient slot. Only a literal zero permits its reuse.

The staged front has 94 nonzero widths. Nonces 0 through 7 take
11 + 7 × 6 bits, nonce 93 takes 20 bits, and the 85 intervening
nonces take 607 bits. Narrowing each of those 85 by two or three bits
reduces 680 bits to 510 or 425. The two high tag bits select the layout.
The last path byte straddles the boundary and marker bytes. Restoring
the high slot first preserves the original order of the path suffix.

| Tag | Width reduction | Front path bytes | High slot bytes | Total saving | Samples |
|---|---:|---:|---:|---:|---:|
| 01 | 3 | 32 | 16 | 48 | 3 |
| 11 | 2 | 22 | 16 | 38 | 7 |
| 10 | 2 | 22 | 0 | 22 | 0 |
| 00 | 0 | 0 | 0 | 0 | 0 |

I used three signed step-16 files and seven unsigned terminal outputs.
Each is paired with its own repacked bytes, including its original path
selection. The 41-byte mean is 3.25 bytes below #1327's reported
44.25-byte mean for 16 streams. The three signed sizes changed by
35,988 → 35,950, 36,123 → 36,075 and 36,556 → 36,518. The packing
badge accepted both forms with the identical signed traces and rejected
bad padding and truncation. All 297 synthetic checks in
`python3 rs-guess/internal/check_packing.py STAGE [FILES...]` passed.
The tool expects a stage containing src/terminal. It reuses the actual
writer and checks the inverse with independent integer arithmetic.

### Byte audit

The baseline uses these ranges before the path displacement. Ends
are exclusive. The format places a 32-byte recovery tag at 14776
in place of nine coefficients. No second saving is counted for it.

| Range | Use |
|---|---|
| 0–3768 | Front as above |
| 3768–4984 | L0 messages with eight reusable 8-byte slots |
| 4984–8824 | 15 rows of 224 bytes each with 32 bytes of storage per row |
| 8824–9856 | L1 messages with seven reusable slots |
| 9856–12928 | 12 rows of 256 bytes |
| 12928–13752 | L2 switch and fold messages with five reusable slots |
| 13752–15256 | 64 coefficients, recovery tag, 28 coefficients |
| 15256–15264 | Last reusable slot |
| 15264–17424 | Nine rows of 240 bytes |

The 21 slots hold 168 path bytes. The 480 bytes of L0 storage hold
48 bytes of opening nonces and another 432 path bytes. This leaves
16,824 fixed bytes, or 16,776 in the best tag. The original signed
36,556-byte fixture has 8,583 + 6,306 + 4,843 path bytes. The trace
audit checked all selected siblings, row payloads and the recovery
tag. Run `python3 rs-guess/audit_paths.py FILE --internal --bits 1600`
on **restored** proofs. The last partial byte of each layer has 2, 4
and 2 unused bits on this fixture. Even joining all three bit streams
would save only one byte here. The signature and trace are outside
the scored field.

With 36 openings the packed path budget is at most 15,991 bytes
for 32,767 scored bytes. At this fixture's 548.1 path bytes per
opening and 238.7 row bytes per opening, a linear estimate with
8,232 − 48 non-row bytes gives room for 31 openings. Thirty-two
would require at most 529.5 path bytes per opening on average.
Path sharing and layer mix change those estimates. They are not a
feasible parameter set or a worst-case bound.

### Other layouts

I reran the development worktree's fold_trials.run for BASE and SIMPLE
at price 0 with 200,000 streams per seed, 571019 and 820173. Each
policy trained on 100,000 samples at seed 401. The 14/11/9 models
already include the change in rows and proof parameters. No row or
path saving was added. The last column subtracts the measured
41-byte mean once as a sensitivity estimate, conditional on keeping
the same front and high slot. These are simulations.

| Layout | Seed | Original mean | Mean trials | Mean with 41 bytes saved |
|---|---:|---:|---:|---:|
| Optimized | 571019 | 34,160.95 | 26,739,465 | 34,119.95 |
| Optimized | 820173 | 34,161.28 | 26,739,279 | 34,120.28 |
| Simplified | 571019 | 34,335.31 | 26,739,270 | 34,294.31 |
| Simplified | 820173 | 34,335.30 | 26,741,304 | 34,294.30 |

All four samples had zero proofs below 32 KiB before and after the
adjustment. Even taking 48 bytes off every sample, the smallest
optimized and simplified sizes were 32,908 and 32,899. The #1291
official stream at 36,157 bytes remains separate from these estimates.

### Sparse exceptions (experiment only)

I tested a different meaning of tag 11. Keep the 425-bit per-field
schedule of tag 01. Use three 7-bit indices for fields needing one
more bit, with 127 as the unused sentinel. This leaves 240 bits for
30 path bytes after the two tag bits. The high slot contributes 16
more bytes. Zero exceptions use tag 01. More than three exceptions,
more than one missing bit per field, a nonzero high slot or insufficient
length require the 22-byte or original fallback when applicable.
The production reader retains the original meaning of tag 11.

On the same ten inputs, three used 48 bytes and seven used 46, for
a mean saving of 46.6. The standalone Lean adapter restored all seven
exception cases byte for byte. Three CPU 6 runs over 7,000 decodes
each measured 9.901, 9.954 and 9.869 µs per proof, including copying
the proof. This estimates additional verifier work before the baseline
reader. It excludes the signature, proof checks and process startup.

The experimental extractor shares the 425-bit decoder. Three index
reads and 85 fixed-address bit repairs cost 2,433 statements. Changing
the branch order to reuse the decoder gives a net 2,458 statements
and 2,349 extra steps in the front reader's static cost at zero tape
length. This projects to 1,047,049 statements with 1,527 left.
The model is not a certificate for this alternative. The small gain
and extra recovery proofs make it a separate experiment.

Run `experiments/sparse.py DEST FILES...` from rs-guess/internal,
compile experiments/SparseTrial.lean with Lean and leanc -O3, and
pass the generated files excluding *.expected to the executable.
Run experiments/SparseCost.lean against the packing package's
compiled modules for the IR size and cost deltas.

## Verifier tests

The Ubuntu linker succeeded with its /usr tree mounted in the build
namespace. The linked baseline matched the saved release with SHA-256
`21e43a0cc7a26ef01d636811f97ff2d71406802f4d1624a6c2b7c397e3ed0286`.
The assembly requires AVX-512, so local execution uses the AVX2 adapter.

The packing-only incremental build checked 86 of 636 modules through
Solution in 117.5 s. Gate passed in 97.4 s and badge compilation took
101.7 s. The extractor now has 1,044,591 statements, leaving 3,985.
Source-rule reported zero findings. These runs reuse organizer and
unchanged submission objects. Their times exclude clean rebuild work.

I compared the three identical signed packed files in alternating order
on CPU 6. The first pair used 12 checks per file and discarded the
first two. The second pair used all 12 and ran mutation tests afterwards.
In each process the badge also handled a separate warm-up. All four
tags were accepted, including a forced tag 10 that kept the high slot.
The tests rejected mutations of the magic, version, tag, high slot and
path, malformed padding, short proof and truncated file.

| Candidate | First forward / reverse medians in ms | Second forward / reverse medians in ms | Decision |
|---|---|---|---|
| Packing only | 36.09 / 36.41 | 36.17 / 35.94 | Control |
| SpeedRows | 36.31 / 36.13 | 36.87 / 59.58 | Skip |
| SpeedLanes4 + LoweredProjection | 35.43 / 35.51 | 35.81 / 35.44 | Keep |

Each cell uses the median of the three per-file medians. CPU speed
varied, especially in the last SpeedRows run. Even without that outlier
SpeedRows showed no consistent improvement. The tested adaptation
in experiments/SpeedRows.patch uses one checked machine-word cursor
and loads the shared 60-element window once for both Horner recurrences.
Apply it within rs-guess/internal for a standalone retest. The lane
variant reuses blockWeights for even and odd weights. It retains #1291's
shared arithmetic and consumes the staged rows directly. Gate passed
for both variants. The incremental builds took 16.7 and 25.9 s.

SpeedMatrix alone rebuilt 3 modules in 7.4 s and passed Gate in
86.9 s. With CPU load from a separate build the direction changed
twice. I repeated with no concurrent build, pinning CPU 4 and
alternating the order across four batches of 20 checks per fixture.

| Batch | Packing median (ms) | SpeedMatrix (ms) |
|---|---:|---:|
| 1 | 37.305 | 35.613 |
| 2 | 37.119 | 36.127 |
| 3 | 35.949 | 35.290 |
| 4 | 35.826 | 34.183 |

I kept the compiled coefficient patterns and specialized gathers.
All twelve per-file comparisons improved in the quiet run.

SparsePhi rebuilt 252 modules in 443.8 s, passed Gate in 89.1 s
and linked in 106.5 s. Batch medians varied by several milliseconds.
I repeated with both badges resident on CPU 4, alternating order for
every pair, discarding four warm-up pairs and measuring 40 per file.
The median paired reductions were 2.44%, 1.99% and 1.71% in ascending
order of original proof size. I kept this change. The internal
SparsePhi module replaces the generated module in the private package
only. All other packages continue using their existing source.

To repeat, use one directory per fixture with proof-16.bin, statements,
vk.hex and packed/proof-16.bin. From the repository root run

```sh
taskset -c 4 python3 submissions/final/rs-guess/internal/bench_packing.py \
  --loader "$loader" --badge "$control" --badge "$variant" \
  --interleave --repeat 40 "$fixtures"/*
```

For fresh processes, replace the last line's options with
`--pairs 4 --repeat 20 --mutations`. Use `--original` for the
baseline executable that expects the original files.

## Combined validation

The staged entry uses 636 Lean modules, seven assembly inputs and
the #1291 claim. A fresh package built without the packed Lean cache
differs from packing alone in exactly SpeedMatrix, SparsePhi,
SpeedLanes4 and LoweredProjection. The final source scan returned
zero findings. The comparator and Lean default kernel accepted the
combined entry. Gate passed with propext, Classical.choice and Quot.sound.
It printed 24 PANIC diagnostics for duplicate normalized declaration names
during compilation and still completed successfully. No optional second
kernel was run.

| Local phase | Archived #1291 build (s) | Combined (s) |
|---|---:|---:|
| Incremental build with comparator and default kernel | 366.2 | 821.7 |
| Gate | 78.4 | 83.7 |
| Badge compilation | 92.1 | 99.5 |

These are separate local runs with different numbers of stale modules.
The combined comparator started from the #1291 cache. Its wall time
includes rebuilding all affected modules. This comparison cannot predict
a clean build time. Gate and badge compilation left 36.3 and 80.5 seconds
against the respective local limits of 120 and 180.

| SHA-256 | Artifact |
|---|---|
| `1be510f8dc6fffae74c70d1affd7378d7370ecabb2acaa025d8f23fb1b9cead2` | Combined manifest in baseline order |
| `1e173066314156452d5dc538cad2569ba9bb2fcfe559e63a1ad9e10852edbad5` | Linked AVX-512 prover |
| `87497dc6f00d80477e0b167907ff5f92e15eec53dc50b0e4e84727884278e06a` | Gate badge |

Each CPU 4 pair used the original signed input with #1291 and its
repacked form with the combined verifier. The last column reruns the
comparison with both verifiers given the identical original file.
Both experiments used 40 paired checks after four warm-up pairs.

| Original proof bytes | #1291 ms | Combined ms | Median paired improvement | Identical file improvement |
|---:|---:|---:|---:|---:|
| 35,988 | 34.776 | 33.060 | 4.97% | 5.03% |
| 36,123 | 34.933 | 33.180 | 5.29% | 4.13% |
| 36,556 | 34.977 | 33.205 | 5.45% | 5.46% |

Four additional batches used fresh processes and one check per
fixture in each process, alternating both fixture and process order.
The pooled medians across the 12 checks were 35.008 and 32.973 ms.
The slowest combined check took 45.283 ms. Startup including warm-up
ranged from 7.635 to 8.394 s for the candidate. All mutation tests
passed. Each process checked three fixtures, so these results differ
from a one-proof-per-process benchmark.

## Full local streams

These measurements used an Intel Core i5-14500 and the local AVX2
prefix adapter. I built the two v3 terminal binaries with the same
Rust toolchain and settings. The release archive contains the separate
v4 assembly. The runner was the repository's local replay driver with
a 7,200 s request timeout, one full stream per variant, candidate first.
Both runs used cores 0,2,4,6,8,10,12,13, seed compact-L0-ab and
131,072 blocks per step. I compared all 16 leaf files and the ordered
statements. Both matched. The services used independent keys.

| Measurement | #1291 | Combined |
|---|---:|---:|
| Timed prover total (s) | 915.450 | 880.550 |
| Timed final step (s) | 15.845 | 16.112 |
| Secure total (s) | 944.320 | 881.065 |
| Secure final step (s) | 24.421 | 20.866 |
| Secure final excess over 20 s | 4.421 | 0.866 |
| Proof bytes | 35,537 | 35,845 |
| Signed file bytes | 160,765 | 162,272 |
| Queries | 1,010 | 1,021 |
| Fresh verifier times (ms) | 36.200, 36.416, 40.189 | 35.569, 34.768, 35.232 |
| Verifier median (ms) | 36.416 | 35.232 |
| Remaining under 64 ms | 27.584 | 28.768 |

The candidate took 34.900 seconds less overall (3.81%). The first 15
steps account for that difference and use the unchanged recursive code.
The candidate timed final step was 0.267 s slower. A single stream per
binary cannot isolate a speed change. All 15 intermediate requests
exceeded 20 s in both modes for both binaries. These are local
correctness runs, and neither met the request limit on this host.

Each timed file matched its secure counterpart byte for byte. The two
service audits each found 31 signatures and 31 replays with zero
refusals, mismatches or live connections. Both final proofs passed
three fresh single-proof badge checks. A fourth process rejected two
statement canaries and seven malformed files per stream.

The candidate's 19,059 path bytes exceeded the baseline's 18,713
by 346. Its tag 11 saved 38, leaving a net increase of 308 bytes.
Restoring the candidate yielded 35,883 bytes and repacking reproduced
the native signed file exactly. Repacking the baseline with tag 01
reduced 35,537 to 35,489. Both independent path audits succeeded.
Both badges accepted the corresponding forms of both signatures.

Use the local AVX2 binaries with the command below for each variant.
Keep each output directory separate. The working directory for the
commands is the repository root.

```sh
f=submissions/final
taskset -c 0,2,4,6,8,10,12,13 python3 -Bu "$f/packed674/integrated/replay.py" \
  "$binary" "$oracle" "$stream" --steps 16 --timeout 7200 \
  --request-lock "$lock" --require-packed --seed compact-L0-ab > "$log" 2>&1
python3 -B "$f/packed674/unified/audit_stream.py" "$stream" "$log"
```

Local artifacts are in .lake/packing. The three stored fixture pairs
are under fixtures. The full runs are in stream-cand and stream-original.
The logs are cand.stream, original.stream, audit-streams.log, certify.log,
combined-paired.log, combined-unchanged.log and combined-fresh.log.
The release archive unified.tar.gz contains the submission under
submissions/final. I checked all 644 files against the staged manifest
and compared the Lean sources to the comparator workspace. Archive
SHA-256 is `75a8019a3f0641a22081e71d3808e0cbdfa884666e80cdf7c4951d07fe4081ad`.
No submission was sent to Yukon.

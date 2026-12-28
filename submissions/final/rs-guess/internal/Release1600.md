# Single-digest release candidate

The development source is `8a45716`. The local branch
`codex/private1600-package` contains only the release files under
`submissions/final/`. Keep the source branch for future builds. The
packaging generators use the original Lean templates from that branch.

## Archive and native build

The release uses the six existing recursive, dispatch, handoff and
circuit assembly files. The new terminal was built from Rust with fat
LTO, one codegen unit, x86-64-v4, PCLMULQDQ, VPCLMULQDQ, GFNI and
AVX512VBMI. The 1600/295 selector and the single-digest accumulator
are included. The separate AVX2 replay build used the same terminal
source and the local AVX2 prefix adapter. Its differential test checked
all 15 general registers at 9,217 sites on 32 inputs each.

| Object | SHA-256 |
|---|---|
| Matrix input | `ae43231f6a3f2b7a933ab32be8e70c3f64b3ebb3a8d23b11d3c6ccb5d608760d` |
| Archive | `5de5da1cc5d48b6fd5863295406146138bf1f3b3e24268b8fbfed0ec1e2e4a1c` |
| AVX-512 release prover | `73de8af57d04523394e51eb4524f453ef91a5ae10259a3ac61d4b69919188c67` |
| AVX2 local replay prover | `b0f74480df2912b43ba7ea32392cd09394c38df860ee58ff35ae7bf84335ae42` |
| Gate badge | `40fe953b76dce431a478b1a87d1931b92b9a56e9a94919f6e2ef51478a7cb1f8` |

The Git tree ID of the entry is `d3175e9fe6065a9a5220d6cc2c2cb6a4ada0b95e`.
It contains 644 files totaling 182,982,312 bytes. The local
`rf-cert final` run on the extracted archive returned `ok`. The Lean
build took 1040.5 s, the comparator and default Lean kernel replay
439.0 s, Gate 71.0 s and badge compilation 97.8 s. The optional second
kernel was omitted. Gate passed with the same duplicate-name diagnostics
as the preceding clean run. The archive audit matched the declaration,
636 Lean files, seven assembly files, manifest, compiled badge and
linked prover. The separate native release link produced identical bytes.

## Local 16-step replay

The Intel i5-14500 host supports AVX2. The release executable requires
AVX-512, so the following data measure functional replay on the local
build. The local replay tool allowed 7,200 s per request. The benchmark
limits were unchanged.

| Mode | Total request time | Final request | Requests over 20 s |
|---|---:|---:|---:|
| Timed | 827.903 s | 16.229 s | 15 of 16 |
| Secure | 822.287 s | 23.064 s | 16 of 16 |

Using seed `compact-L0-ab` and fresh service keys, all 16 signed files
matched byte for byte. The service replayed all 31 signatures with zero
refusals and zero mismatches. The final proof contains 36,123 bytes
and the 163,422-byte signed file includes 1,029 queries. Its SHA-256 is
`401ef66856afee1855e4d4f238aac6ab271a0852deb0f32995298837373a4881`.
The independent path audit recovered 8,421, 6,120 and 4,758 bytes,
including per-layer rounding. The fixed part is 16,824 bytes.
The badge accepted the step-15 checkpoint and both children and
rejected a wrong statement and a modified child.

| CPU | Startup through warm-up in seconds | Signed checks in ms | Median in ms |
|---|---:|---|---:|
| 19 | 13.613–14.216 | 63.296, 61.221, 61.860 | 61.860 |
| 4 | 8.834–9.310 | 40.035, 42.270, 39.054 | 40.035 |

Each CPU ran three fresh processes for the signed proof and a fourth
for the two canaries and seven mutations. All six signed checks passed
and every negative case was rejected. CPU 19 has 2.14 ms of median
margin on this fixture. The earlier five-step measurement also showed
a batch over the limit.

## Yukon certificate timeout

[Validation #1249](https://github.com/Layr-Labs/recursion.fast/pull/1249)
ran commit `324f97ab161a0f5d6baf3141c29cdd25621bfb9a` with the exact
release tree `d3175e9fe6065a9a5220d6cc2c2cb6a4ada0b95e`. The
[job](https://github.com/Layr-Labs/recursion.fast/actions/runs/52195719922)
stopped at certification. Its [diagnostic ZIP](https://github.com/Layr-Labs/recursion.fast/actions/runs/52195719922/artifacts/18011503652)
contains `evaluation.json.cert.json` and no stream evaluation.

| Phase | Recorded seconds | Cap in seconds |
| --- | ---: | ---: |
| Lean build | 708.4 | 1,200 |
| Comparator and default kernel | 602.0 (timeout) | 600 |
| Gate | 88.4 | 120 |
| Badge build | 134.1 | 180 |

Gate passed. The kernel timeout left the certificate provisional.
The elapsed time includes termination and gives no upper bound on the
time needed to finish. There is no official prover time, proof size,
verification latency or score from this attempt.

## Local address table replay optimization

The revised candidate changes three Lean files relative to `c3c5ea2`.
`PrivateLayout` computes a product's address by counting smaller
nonzero masks and subtracting the number of powers of two among them.
[CheckIndex.lean](CheckIndex.lean) checks all six offsets, widths and
1,024 addresses against the old loop. It is a standalone regression
test outside the submission import closure. Lean reported only
`propext` and `Quot.sound` for the equality.

`BlockLayout` proves that a single traversal with indices gives the
same allocated addresses as the original lookups. `PhysicalRows`
derives the count of 974 rows from that allocation and proves all
three indices in each row refer to checked, nonzero mask positions.

The table gives seconds spent checking the affected declarations on
CPU 4 of the local i5-14500 with Lean 4.36.0, in execution order.
The profile includes the three changed modules and the mask bound
in PrivateOpening. The totals exclude import, export and other modules.

| Version | BlockLayout | PhysicalRows | Mask bound | Total |
| --- | ---: | ---: | ---: | ---: |
| Original | 11.432 | 21.190 | 4.104 | 36.726 |
| Revised | 0.556 | 0.275 | 0.101 | 0.932 |
| Revised | 0.485 | 0.202 | 0.152 | 0.839 |
| Original | 8.682 | 14.481 | 3.044 | 26.207 |

Both pairs favor the revised proofs. The independent clean builds
do not establish an end-to-end speedup. The revised local `rf-cert final`
returned `ok` with 1,078.4 s for the build, 484.6 s for the comparator
and default kernel, 91.9 s for Gate and 117.1 s for badge compilation.
The earlier comparator time was 439.0 s. Gate reported only
`propext`, `Classical.choice` and `Quot.sound`.

The archive audit checked 644 files totaling 182,984,988 bytes.
The archive SHA-256 is `2a1fda30a034547210e715a20ffa0c729d2134b87a9f9a3048684b223a8b9cfa`.
The new badge SHA-256 is `72a8b91997c1b88656ec45c20c39e24d42bdf8025c025e04a62b47c36b2be032`.
The linked AVX-512 prover matched the previous binary byte for byte.
The new badge checked the archived AVX2 stream fixture above. It
accepted both children and the checkpoint, rejected the wrong statement
and changed child, accepted all six final checks and rejected all nine
negative cases on each core. The fresh-process medians were 46.163 ms
on CPU 4 and 67.147 ms on CPU 19. Startup through warm-up peaked at
13.805 s. CPU 19 exceeded the verifier cap. No new target run is
included in these measurements.

To reproduce, use the Nix shell and a fresh directory for `lean`.
Set `packed` to the cached bit-packed sources and `cert` to the
corresponding local certificate run. For each profile use that tree's
Lean search path, including the organizer and its dependencies.

```bash
f=submissions/final
python3 -B "$f/rs-guess/internal/package.py" --packed "$packed" --split 1600 "$lean"
diff -qr "$lean" "$cert/work/tree/submission"
ps -eo pid,etime,rss,comm --sort=-rss | head
lean -j1 -s131072 "$f/rs-guess/internal/CheckIndex.lean"
RF_SOURCE="$cert/work/tree/submission" LEAN_NUM_THREADS=1 \
  taskset -c 4 lean -j1 -s131072 --run "$f/packed674/Profile674.lean" \
  BlockLayout PhysicalRows PrivateLayout mask_bounds._proof_1_1
```

## Extractor resource proof replay

Relative to `6ab3add`, only `PrivateTerminal` and `PrivateFinish` changed
in the package. The generator now takes [PrivateTerminal.lean](PrivateTerminal.lean)
from the maintained sources. The size and fuel proofs share a bound on
the three setup stages. The size calculation reuses the normalization
and emission sizes, and the proof that the prefix emits nothing combines
the stage proofs. Lean checked the same terminal size of 466,350 and
program size of 1,027,085 statements with the same fuel bound.

Use the packaging and profiling commands above with the last line of
the profiler invocation changed to `PrivateTerminal PrivateFinish`.
The table gives local CPU 4 declaration checking times in seconds in
execution order, with a fresh process for each row.

| Version | PrivateTerminal | PrivateFinish | Total |
| --- | ---: | ---: | ---: |
| 6ab3add | 5.383 | 1.861 | 7.244 |
| Revised | 2.891 | 0.012 | 2.903 |
| Revised | 2.878 | 0.012 | 2.890 |
| 6ab3add | 5.342 | 1.693 | 7.035 |

An independent experiment rewrote lane offsets before checking four
geometry proofs. It increased their total from 10.785 to 15.146 seconds,
so the package retains the original geometry proofs.

The local `rf-cert final` passed. The build took 1,028.1 s, comparator
and default kernel 430.0 s, Gate 93.3 s and badge compilation 109.7 s.
The paired profiles support a saving of about four seconds. The larger
difference between independent certification runs includes other variation.
The audited archive contains 644 files totaling 182,986,641 bytes and has
SHA-256 `95d1fba997fc1db15991838129ccd9610ed217f1cf9be5ca2d997408fd172416`.
Both the verifier and the AVX-512 prover matched the previous binaries
byte for byte.

On the archived AVX2 fixture the badge accepted both children and the
checkpoint, and rejected the wrong statement and changed child. All six
final checks passed. Each core rejected all nine negative cases. The
median was 42.980 ms on CPU 4 and 63.504 ms on CPU 19. One CPU 19 run
took 74.258 ms and the preceding batch exceeded the 64 ms median cap.
Target performance remains unverified.

## Yukon secure step timeout

[Yukon #1254](https://github.com/Layr-Labs/recursion.fast/actions/runs/52207370896)
tested commit `91b2c14154cc55e3443634ba3b4055d172d32fed`. Its
`submissions` tree `4c5f717fa6b9f2fa46df26363586059a3201eae0` matches
the staged release at `70ee2c6`. Relative to #1249, eleven Lean files
changed and the prover and claim stayed identical. This is a separate
release from the local extractor experiment above.

The [diagnostic ZIP](https://github.com/Layr-Labs/recursion.fast/actions/runs/52207370896/artifacts/18017600086)
has SHA-256 `58931c06a0914178680832741f02cb5e27b533277d88eb7d929afb63f93abb1d`.
In `evaluation.json.cert.json` the certificate status is `ok`. The
build took 697.1 s, the default kernel and comparator 523.8 s of 600 s,
Gate 88.7 s and badge compilation 134.0 s.

`evaluation.json` records `REJECT` during secure replay. All 16 timed
steps completed in 30.161 s total, with 31 signatures and a 35,925-byte
final proof in a 162,461-byte file. Timed step 16 took 11.855 s.
Secure steps 1–15 completed. Step 16 exceeded 20 s. The last reported
search and opening times were 0.650 s at L0 and 1.344 s at L1. L2
reported 0.924 s for CRT and leaves, with no search completion in the
log. The tail does not identify which operation was running at timeout.
Full replay equality, final acceptance and verifier latency remain
unverified. There is no score.

## Shorter optional searches

The private terminal accepts `TERMINAL_HORIZON` from 0 to 48. The default
is 26 for 1600/295 and 48 for 1841/54. Set it to 48 to reproduce
the original 1600/295 policy. The budget counts windows of
1,048,576 logical probes across the three layers. Mandatory draws count
toward that budget and always finish, so it cannot impose a deadline.
After the budget is spent the selector retains the best result already
found and skips optional work. Both execution modes use the same policy.
The verifier, error accounting and proof format are unchanged.

The table combines two 50,000-sample simulations using the same seeds
and mandatory draws. The last column gives the separate 99th percentiles
of total logical trials, including mandatory draws, in millions.

| Windows | Mean proof bytes | Mean trials in millions | p99 by seed in millions |
| ---: | ---: | ---: | ---: |
| 48 | 35,828.76 | 43.35 | 61.60 / 61.75 |
| 16 | 36,105.41 | 20.50 | 37.08 / 37.39 |
| 8 | 36,222.43 | 14.87 | 32.50 / 32.83 |
| 0 | 36,314.08 | 11.42 | 30.92 / 31.30 |

Eight windows retained about 92 bytes of mean savings over the first
valid draws and reduced mean trial count by 65.7% relative to 48.
The local AVX2 build used eight windows, the same leaf seed as above
and fresh oracle keys. All 16 secure outputs matched the timed files,
with 31 signatures, 31 replays, zero refusals and zero mismatches.
Step 16 took 16.403 s timed and **20.800 s secure** under a local 240 s
timeout. Its secure search and opening times totaled 0.841 s. The local
request exceeded the target cap and the different keys preclude a
paired timing claim.

The signed file had 165,381 bytes, 1,043 queries and SHA-256
`42484339d5a19e6f257800873d2a6d2ab003e8226b59c9aa70caee6bce9a9d19`.
The path audit recovered 8,583 + 6,306 + 4,843 bytes, giving 36,556
proof bytes with the fixed part. The local badge built from the exact
Lean sources of `70ee2c6` accepted the checkpoint and both children,
rejected the wrong statement and changed child, accepted six final
checks and rejected all nine mutations on both cores. Median latency
was 48.292 ms on CPU 4 and 61.136 ms on CPU 19. Startup through warm-up
peaked at 11.691 s for the final checks.

The AVX-512 build linked locally. The AVX2 and AVX-512 builds used
identical terminal source directories. Of the 644 packaged files only
`prover/unified-accelerated.s` changed from `70ee2c6`. The archive SHA-256
is `2e33afd06dcbe29eb4578e615eed8d0d21fa81e40f8e2aab1abea1d067f0bc2c`.
The earlier certificate covers the unchanged Lean sources. This new
archive still needs a fresh harness run on the target.

For reproduction set `fixture` to the 1841 bit-reference directory,
`PACKED674_STAGE` to the pinned release and `matrix` to the original
matrix above. Use fresh output directories and the release linker.

```bash
set -euo pipefail
src=submissions/final/rs-guess/internal
t=submissions/final/packed674/unified/terminal
export OPENBLAS_NUM_THREADS=1
python3 -B "$src/test_horizon.py"
for h in 48 16 8 0; do
    python3 -B "$src/stage.py" "$fixture" "$out/h$h" --split 1600 --horizon "$h"
    python3 -B "$src/holdout.py" "$out/h$h/src/terminal" --split 1600 --horizon "$h"
done
export TERMINAL_COLUMNS=14 TERMINAL_DRAWS=15-12-9-private-1600 TERMINAL_HORIZON=8
ps -eo pid,etime,rss,comm --sort=-rss | head
FINAL_ASM=accelerated UNIFIED_CPU=v3 bash "$t/build-final.sh" "$out/v3" "$matrix"
bash "$t/compact_l0/local_avx2/link_local.sh" "$out/v3/final.s" "$out/local"
mkdir -p "$out/entry"
git archive 70ee2c6 submissions/final/lean submissions/final/claim.json |
    tar -xf - -C "$out/entry"
ps -eo pid,etime,rss,comm --sort=-rss | head
REUSE_RECURSIVE=1 UNIFIED_CPU=v4 bash "$t/package-native.sh" "$out/v4" "$matrix" "$out/entry/submissions/final"
diff -qr "$out/v3/src/terminal" "$out/v4/asm-accelerated/src/terminal"
```

Use the replay and audit commands below with `$out/local/prover` for
the local stream and the matching certificate directory for the badge.

## Accepted 12-window release

[Yukon #1262](https://github.com/Layr-Labs/recursion.fast/actions/runs/52227425875)
accepted the 12-window candidate on the final-proof-size track. Its
development source is `871aa9574beec2ed0df4891c6e2c4f621cea1bee`.
The evaluated [entry](https://github.com/Layr-Labs/recursion.fast/tree/4485a83950b06a5b6264be515239d23ee2c87750/submissions/final)
has Git tree `1fde3d4a90f915f1cabd77b6e1e9f484daad4bae`. The 644 files
from the local archive reproduced that tree exactly. All seven assembly
hashes matched the evaluation. The archive SHA-256 is
`29fb048578fe63416826b0d7aa4931cacb0d4bb5b14e467fc790aba47aae6018`.
The eight-window build above has different Lean and assembly trees.

The [diagnostic ZIP](https://github.com/Layr-Labs/recursion.fast/actions/runs/52227425875/artifacts/18026135998)
has SHA-256 `11bef3d5c09386a0ca702fa995264215b535522218fdb3a17946cf338dfbd446`.
The certificate returned `ok`. Build, comparator and default kernel,
Gate and badge compilation took 697.5, 521.1, 88.6 and 133.4 seconds
respectively. The job used group 29 with label `recursion-amd-zen4-r7a`
and AMD EPYC 9R14 on both machines. The runner name started with
`recursion-r7a-02`, whereas the local rulebook names `recursion-r7a-01`.
The pinned adapter at `e321d110` checks the group label and hardware.
The evaluation reports `ACCEPT`, comparable and nonprovisional.

| Official measurement | Result |
| --- | ---: |
| Timed steps 1–16 | 29.581574 s |
| Secure steps 1–16 | 87.254440 s |
| Step 16 timed / secure | 11.222994 / 17.978683 s |
| Proof / signed file | 36,251 / 163,986 bytes |
| Final verifier runs | 62.190, 62.139, 62.109 ms |
| Product score | 1,072,361.626 |

All 16 outputs matched byte for byte under the harness replay check.
The service recorded 31 signatures and 31 replays with zero mismatches
or refusals. The proof met the 36,500-byte stretch goal. Proving exceeded
the 29-second objective by 0.582 s. The median verifier margin was only
1.861 ms and the slowest secure request had 2.021 s to spare.
The final track passed. Intermediate checks exceeded the every-track cap.

## Reproducing the original release

Exporting `c3c5ea24d7f52ccdab4455dc5cb6305a1fb19115` reproduced the
archive hash above. The AVX-512 executable refused setup on this host
as its CPU guard requires x86-64-v4, PCLMULQDQ, VBMI, GFNI and VPCLMULQDQ.
The target result above applies to the later 12-window entry. The
development checkout retains the original certified baseline.

For a private target check, use a fresh candidate directory, a clean
harness with the archive extracted into the empty final slot, and the
Nix development shell. From the development checkout the archive and
manifest for the original timed-out version can be reproduced with the following commands. Set `candidate`
to a new absolute directory before running them.

```bash
set -euo pipefail
mkdir "$candidate"
git archive c3c5ea24d7f52ccdab4455dc5cb6305a1fb19115 submissions/final |
    tar -xf - -C "$candidate"
(
    cd "$candidate"
    find submissions/final -type f -print0 | LC_ALL=C sort -z |
        xargs -0 sha256sum > SHA256SUMS
    tar --sort=name --owner=0 --group=0 --numeric-owner --mtime=@0 -cf - submissions/final |
        gzip -n > unified.tar.gz
    echo '5de5da1cc5d48b6fd5863295406146138bf1f3b3e24268b8fbfed0ec1e2e4a1c  unified.tar.gz' |
        sha256sum -c -
)
```

Run `rf-cert final` in the clean harness. Use the resulting directory
as `cert`, the service binary as `oracle`, the Lean runtime loader as
`loader` and a fresh output directory as `stream`. From the development
checkout run the diagnostics below. The replay script checks equality.
The official harness enforces sandboxing and the season timing limits.

```bash
p=submissions/final/packed674
u="$p/unified"
python3 -B "$u/audit_package.py" "$candidate" "$cert" --replay-binary "$cert/bin/prover"
ps -eo pid,etime,rss,comm --sort=-rss | head
python3 -Bu "$p/integrated/replay.py" "$cert/bin/prover" "$oracle" "$stream" \
    --steps 16 --timeout 240 --request-lock /tmp/rf674-native.lock \
    --require-packed --seed compact-L0-ab > "$stream.log" 2>&1
python3 -B "$u/audit_stream.py" "$stream" "$stream.log"
python3 -B submissions/final/rs-guess/audit_paths.py "$stream/proof-16.bin" --internal --bits 1600
python3 -B "$u/checkpoint.py" "$cert" "$oracle" "$stream" --loader "$loader"
python3 -B "$u/check_final.py" "$cert" "$oracle" "$stream" --loader "$loader" --steps 16
```

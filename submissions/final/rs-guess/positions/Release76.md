# AVX2 packaging and validation

The submission candidate uses the private 1600/295 entry and the 26-window cost-aware selector. Its 14-column terminal uses 15/12/9 draws. The four Lean replacements are SpeedMatrix, SparsePhi, SpeedLanes4 and LoweredProjection. The private template retains the existing fallback and extractor. Its wire predates the optional narrow packing in the development baseline. Do not compare the older packed master's file length with this entry as if they were the same build.

The public 7/6 variants use 12 shortened columns, public positions, two extra elimination passes and the recovered 14/11/9 and 15/11/9 schedules. Both use a 0.7-byte window price. The joined entry point signs the intermediate child, checks it, constructs the terminal witness and signs the output. It does not read a child proof or any matrix files from the experiment directory. The five matrix assets are public templates and projection indices, compressed as LZ4 blocks before assembly generation. The proof-dependent coefficients are still computed from the actual disclosure.

The [14/11/9 certificate](Proof76.md) now has a concrete solution template and extractor. The public timings below predate the change to the seed and row hashing. Remeasure with fresh signed files before using them to assess the certified variant.

## Inputs

Use the repository Nix shell. Set these variables to absolute paths.

- `CERT` points to the original private certificate run with status ok and the 636 unpacked Lean sources in `work/tree/submission`. The reference run used the [clean private certificate](../internal/README.md) with a 1,027,085-statement extractor.
- `PRIVATE` is the original 26-window 1600/295 crate staged for assembly, before the narrow packing changes. Its hook must already define `unified_step`.
- `TOOLS` contains the pinned `asm-compat.py` and `suffix-asm.py`.
- `RUN` is the [recovered build](Speed.md) containing the AVX2 prefix, templates, plans, service and signed fixtures. `DRIVERS` holds the staged accelerated crates with the cost-aware tables. These can be the same directory.
- `OUT` is a new absolute build directory. Use a short path for the service socket. Set `LZ4` to an absolute path to liblz4.so. The shared library is used only at build time.

```sh
set -euo pipefail
src="$PWD/submissions/final/rs-guess/positions"
mkdir "$OUT"
python3 -B "$src/speed_replay.py" "$OUT/kernel" > "$OUT/kernel.log"
bash "$src/native76.sh" "$PRIVATE" "$RUN" "$TOOLS" "$OUT/control26"
bash "$src/release76.sh" "$CERT" "$OUT/control26" "$OUT/accelerated" "$OUT/kernel"
bash "$src/release76.sh" "$CERT" "$OUT/control26" "$OUT/reference"
for q in 14 15; do
    python3 -B "$src/package76.py" "$DRIVERS/recovered$q" "$RUN" "$OUT/r$q" "$LZ4"
    bash "$src/native76.sh" "$OUT/r$q" "$RUN" "$TOOLS" "$OUT/public$q"
    bash "$src/test_package76.sh" "$OUT/r$q" "$OUT/public$q" "$RUN" "$q"
done
```

The two private archives contain only `submissions/final/{claim.json,lean,prover}`. The reference preserves the original Lean sources verbatim. Each release build compares the rendered challenge against the private challenge, runs the quick source and assembly checks, and compares the static executable with the local link. For full verification, extract the candidate into the empty final slot of a clean checkout of the same harness with the organiser dependencies prepared, and run `rf-cert final`. Use the resulting badge for local checks. The research kernel replay is an additional diagnostic.

The AVX2 adapter retains the original internal symbol name `lvm_main_v2`. The dispatcher requires x86-64-v3 and PCLMULQDQ and always calls the adapter. Neither the portable nor the AVX-512 prefix is linked. The original setup self-test can still print the names of multiple CPU tiers while requesting the same adapter.

## Signed comparison

```sh
mkdir -p "$OUT/service/release"
cp "$RUN/service/release/rf-oracle" "$OUT/service/release/"
JOINED76=1 python3 -B "$src/signed_stream.py" "$OUT" "$OUT/control26/setup" > "$OUT/joined.log"
```

The local comparison shares the first 15 steps, then runs the three linked executables against the same checkpoint and last leaf. Each one signs twice. Secure replay must reproduce all 18 files, with 35 signatures, 35 replays and zero refusals or mismatches. This diagnostic uses relaxed timeouts and a local service. It does not qualify as a scored run.

## Measured results

The accelerated private archive has SHA-256 `32b5bf7d4e079454b3b59d14d491d9f4fbee091d048b6425c13535500fdd4397`. All 643 file contents matched their manifest. The entry contains 636 Lean modules, six assembly files and the claim, totaling 156,660,249 bytes. The harness linked a 37,324,368-byte static executable identical to the one used below. The private control uses the historical 26-window release protocol. The new AVX2 dispatcher and accelerated Lean sources differ from the historical AVX-512 submission.

Full local `rf-cert final` returned `ok` with no provisional reasons. The build took 976.8 s, comparator and Lean kernel 470.5 s, Gate 80.6 s and badge compilation 107.9 s. The declared knowledge error is 2^-128 per query, completeness error zero, qV 16,384 and extractor fuel 2^48 + 8192 t. The optional second kernel was not run. The separate development replay checked 271 modules in 187.077 s and Recover76 separately in 15 ms. That replay covers partial lemmas for the public entry.

One fresh local stream used the AVX2 adapter and eight workers. The common first 15 steps took 865.114 s timed and 870.236 s secure. The service reproduced all files with 35 signatures, 35 replays and no refusals or mismatches. The Rust readers checked both public outputs, rejected the other schedule and mutations in the body and at either end of the disclosure. The table counts proof bytes without the signed wrapper.

| Entry | Proof bytes | Signed bytes | Queries | Timed final s | Secure final s | Timed total s | Local time × bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| Private 26 | 35,830 | 162,039 | 1,019 | 17.216 | 22.797 | 882.330 | 31,613,881 |
| Public 14/11/9 | 34,087 | 155,931 | 993 | 14.853 | 19.286 | 879.968 | 29,995,458 |
| Public 15/11/9 | 34,845 | 159,091 | 1,012 | 15.828 | 18.839 | 880.943 | 30,696,442 |

The 14-draw public entry reduced the local product by 5.12% on this stream. Both nonce luck and path sharing vary across streams. Earlier split-driver proofs used other draws. These results do not isolate the effect of repricing the selector.

## Yukon projections

[project76.py](project76.py) takes the archived local [AVX2 stream log](../internal/Release1600.md), the joined log and one or more official diagnostic ZIPs. The two references were the accepted [26-window](https://github.com/Layr-Labs/recursion.fast/tree/2751660b438ef0d033cf0fb46c599ec2bab831d7/submissions/final) and [12-window](https://github.com/Layr-Labs/recursion.fast/tree/4485a83950b06a5b6264be515239d23ee2c87750/submissions/final) AVX-512 submissions. The historical AVX2 denominator is 811.674 s timed and 799.223 s secure for the prefix, and 16.229 s timed and 23.064 s secure for the terminal. The older portable prefix in ratios.csv is substantially slower and would give an overly optimistic estimate here.

| Reference | Timed prefix | Timed final | Secure prefix | Secure final |
|---|---:|---:|---:|---:|
| 26 windows | 0.022607 | 0.695507 | 0.086945 | 0.793080 |
| 12 windows | 0.022618 | 0.691539 | 0.086679 | 0.779513 |

Using the corresponding factor for each phase gives the following estimates for a comparable AVX-512 build. The delivered archives are AVX2-only. The ranges show sensitivity to the two references and are not confidence intervals. The largest estimated intermediate request was 1.47 s timed and 6.05 s secure using individual step ratios.

| Entry | Projected timed total s | Projected secure final s | Projected product |
|---|---:|---:|---:|
| Private 26 | 31.47–31.53 | 17.77–18.08 | 1,127,661–1,129,751 |
| Public 14/11/9 | 29.84–29.89 | 15.03–15.30 | 1,017,120–1,018,789 |
| Public 15/11/9 | 30.51–30.57 | 14.69–14.94 | 1,063,229–1,065,069 |

The accepted 26-window run scored 1,072,252. Only the uncertified variants project below that score. A different estimate that normalizes the current private timings to that accepted run gives 957,428 for 14/11/9. This alternative assumes unchanged prefix cost and a proportional terminal speedup. Neither approach models the long mandatory grinding tail or proves compliance on a new stream.

### Private badge timing and risk

The Gate-built verifier accepted the 35,830-byte proof in three fresh processes on each core. A fourth process on each core rejected two statement canaries and seven mutations. All times include signed-file parsing. Startup through warm-up ranged from 12.005 to 12.719 s on CPU 19 and 7.826 to 8.400 s on CPU 4.

| Local core | Local checks in ms | Local median ms | Estimated Yukon ms using private references |
|---|---|---:|---:|
| 19 | 59.496, 54.191, 58.069 | 58.069 | 58.23–58.33 |
| 4 | 39.713, 44.870, 41.903 | 41.903 | 64.93–65.04 |

The historical local private medians were 61.860 and 40.035 ms respectively. The two accepted Yukon medians were 62.033 and 62.139 ms. For each row the estimate multiplies the new local median by the historical Yukon median divided by the historical median on that core. The generic #1053 verifier multiplier of 1.66 in check_final.py instead gives 69.56 ms on CPU 4. **The 64 ms target remains at risk.** The private certificate checks the theorem, not this hardware-dependent cap. Neither public build has a badge timing.

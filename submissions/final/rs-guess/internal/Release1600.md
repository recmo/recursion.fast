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

## Remaining release check

Exporting `c3c5ea24d7f52ccdab4455dc5cb6305a1fb19115` reproduced the
archive hash above. The AVX-512 executable refused setup on this host
as its CPU guard requires x86-64-v4, PCLMULQDQ, VBMI, GFNI and VPCLMULQDQ.
Task 42 remains open until the release binary passes on target hardware.
Keep master at the baseline pending that check.

For a private target check, use a fresh candidate directory, a clean
harness with the archive extracted into the empty final slot, and the
Nix development shell. From the development checkout the archive and
manifest can be reproduced with the following commands. Set `candidate`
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

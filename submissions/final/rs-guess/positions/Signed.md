# Signed AVX2 comparison against e432ba4

See [the subsequent native evaluator](Native.md) for updated measurements and keyless replay.

The 7/6 public-position prototype fit **144 pages** and produced a final proof **195 bytes larger** on one fresh stream. Keep master. The Rust reader accepted both signed files. This is a local development measurement, with no official badge timing, keyless prover replay or certificate for the new variant.

## Measurements

Steps 1–15 took 821.977 s with the repository's AVX2 prefix adapter. Both step-16 drivers used the same 613,952-byte checkpoint, final leaf, statement, public key and service. Signatures use separate indices. Both used native Rust builds with AVX2, eight workers and release LTO disabled. The baseline uses the staged 26-window release with master's nonce packing. The trial uses heights 22/20, queries 31/20 and grinding 20/20 for the intermediate and preserves the final 15/12/9 opening schedule.

| Metric | Master | Trial |
|---|---:|---:|
| Final proof bytes | 35,771 | 35,966 |
| Signed file bytes | 161,980 | 164,484 |
| Final trace entries | 1,019 | 1,047 |
| Sibling bytes at L0 | 8,330 | 8,452 |
| Sibling bytes at L1 | 6,029 | 6,344 |
| Sibling bytes at L2 | 4,636 | 4,789 |
| Initial commitment and seed (s) | 8.224 | 7.557 |
| Shared reduction (s) | 1.798 | 1.764 |
| Step 16 including matrix work (s) | 16.587 | 48.455 |
| Rust replay with prepared matrix, median (ms) | 296.94 | 292.67 |

Both use the same domain sizes. The trial sends two fewer field elements in each of 15 L0 rows, saving 480 bytes. It adds 59 disclosure bytes. Nonce packing saved 48 bytes on master and 22 on the trial. The trial used 590 more sibling bytes across the three sampled multipaths. The net change is −480 + 59 + 26 + 590 = +195 bytes. One draw cannot establish an expected size change.

Trial step 16 sums the signed child (2.934 s), online matrix pipeline including inverse checks (33.262 s) and successful terminal process (12.258 s). Development retries and waiting are excluded. The initial matrix used stale signature addresses and an incorrect last polynomial offset. The initial placement zeroed the last 256 coefficients of every lane and failed the opening check. The successful run uses the full 24,832 coefficients per occupied lane before moving to the next lane. All raw, reduced and accumulator checks passed.

Adding measured components gives 838.565 s for master and 870.432 s for the trial. The local time × bytes product rises 4.37%. Excluding the entire trial matrix pipeline would give a 15.192 s step 16. That is a projection assuming free matrix preparation.

## Layout and checks

The signed child has 161,872 proof bytes, 1,624 queries and 277,143 trace bytes. The tagged trace occupies 34,643 words plus 597 signature words. The matrix has 242,731 raw private cells, 188,718 after release elimination, then 163,165 and 152,278 after the two extra passes. Adding 2,046 accumulator and header cells gives 154,324 live typed words. The reduced matrix has 1,648,897 terms before accumulator installation.

| Region | Allocated 64-bit words |
|---|---:|
| Six Keccak checkpoints, 2,488 active rows padded to 2,560 | 384,000 |
| Typed region including slack and pair alignment | 154,602 |
| Tagged trace and signature | 35,240 |
| 17 input lanes with pair alignment | 7,650 |
| 208,353 bit cells in 13 planes | 8,192 |
| Total | 589,684 |

This leaves 140 words in 144 pages. Twelve shortened columns suffice. The proof does not drop a fold.

The standalone reader starts from the independently computed statement, vk, public setup, signed file and public matrix. It reconstructs the omitted polynomial, sumcheck targets and opening weights. Regeneration from the final disclosure and first nine signed responses reproduced the prover matrix and retained indices byte for byte in 33.291 s. The reader checks the expanded chain against the cache and consumes the exact signed trace. Rust timings include signature checking and loading the prepared matrix. Master took 311.00, 292.79 and 296.94 ms. Trial took 290.69, 301.40 and 292.67 ms. Neither Rust reader demonstrates compliance with the 64 ms badge cap. Both rejected a proof mutation and a changed statement. The trial also rejected changes to the first and last disclosure bytes.

Run [signed.sh](signed.sh) with a fresh output directory from the repository Nix shell. Set MASTER_NATIVE to the staged 26-window crate with resolved dependency paths, RF_SETUP to the release Q binaries directory and LEAN_PATH to the built certificate libraries. [verify_signed.sh](verify_signed.sh) repeats public regeneration and replay from the experiment directory. The scripts use the local signing service and leave production dispatch unchanged. Earlier fixture counts in this directory predate the two matrix corrections. See [todo.md](todo.md) for the remaining work.

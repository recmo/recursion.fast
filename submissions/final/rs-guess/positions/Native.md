# Native public-position evaluator

This development branch tests all three changes together on origin/master e432ba4. It keeps the intermediate FFT RS WHIR schedule at 7/6 with 31/20 queries, specializes the positions, and runs two additional elimination passes. The final RRS rates, query counts and 26-window search stay fixed. Production dispatch, fallback, assembly and claim remain unchanged.

## How to reproduce

Run [signed.sh](signed.sh) as described in [Signed.md](Signed.md) in a Nix shell with the staged release dependencies. The shell checks AVX2 support and uses the repository's AVX2 adapter for steps 1–15. The native terminal and control use eight threads. No portable fallback is included in this benchmark.

The setup runs [calibrate.py](calibrate.py) and [template.py](template.py) once to build static matrices, retained addresses and update lists. Three synthetic chain inputs distinguish the coefficients and routing addresses. The first two complement every slot and choose distinct first-level vanishing values. The third resolves aliases between the other values. Generation checks plan sizes, alias counts and routing offsets. This is an empirical approach. A production template would need a verified derivation from circuit operations.

[dynamic.rs](dynamic.rs) computes both sets of opening positions, quaternary routing slots, cap offsets, fold weights, glue and evaluation coefficients from the eleven expanded digests. The prover derives its own 59-byte disclosure. The reader obtains these bytes from the proof and walks the nine service responses. Both use a fixed list of 152,278 private addresses and add 2,046 accumulator and header words. The public matrix needs 32,812 word updates, including 1,756 routing addresses. Neither process needs a per-proof file of coefficients.

## What was checked

- For small positions a vanishing coefficient can be zero. The reference generator removes zeros and can choose a different elimination order. Keeping explicit zero slots in the native template preserves the layout. [test_template.py](test_template.py) and [equivalence.cpp](equivalence.cpp) compare every raw coefficient to Lean and substitute the release inverse and both extra inverse maps before comparing to the reduced matrix. They combine the two additive selectors as the gate equation does. All-zero, small-position and ordinary held-out inputs passed. These checks cover fixed inputs and the reduced-to-raw direction. They do not prove all valid raw assignments project correctly.
- [Chain.lean](Chain.lean) proves exact consumption of both chains with an arbitrary continuation in both directions. The functional oracle lemma assumes that signed responses agree with the oracle. General acceptance by sequential replay makes no such assumption. The conditional query bound reserves nine calls for the new prefix and 16,375 for the remaining verifier.
- [verify_signed.sh](verify_signed.sh) regenerates a reference matrix from the serialized final proof and signed responses, then separately runs the native reader and mutation checks. The protocol's keyless prover replay is a distinct test. It replays the prefix, both step-16 drivers and the trial child in the order signed.

The measurements below are local. The AVX2 prefix exceeds the official 20-second step limit here. Local service and process timeouts are 1,200 seconds. The Rust reader timings include reading the matrix and setup files. The compiled Lean badge and the 64 ms verifier cap remain open. No new 128-bit certificate or production score is claimed.


## Three fresh AVX2 streams

Each row compares the two drivers with the same signed prefix, final input, verification key and oracle. Step 16 includes actual child generation, dynamic matrix construction, the terminal and signing. The trial uses two separately timed processes. Setup, independent reference cross-checks, keyless replay and verification are outside the product. Stream 2 included a 33.168 s independent Lean reference generation between the two trial processes, excluded because neither driver consumed those files. In streams 3 and 4 reference regeneration occurred after both drivers finished.

| Stream | Prefix s | Master step 16 s | Trial step 16 s | Master bytes | Trial bytes | Δ bytes | Local product Δ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2 | 846.217 | 16.534 | 14.984 | 35,852 | 35,566 | −286 | −0.98% |
| 3 | 816.914 | 16.629 | 15.418 | 35,912 | 35,434 | −478 | −1.47% |
| 4 | 953.327 | 16.782 | 16.088 | 35,846 | 35,477 | −369 | −1.10% |

The trial saved 378 bytes and 1.15 seconds on average. The mean of (prefix seconds + step 16 seconds) × final proof bytes fell 1.18%. These samples do not establish expected performance on the official host. The earlier offline implementation on stream 1 produced a 195-byte increase. Its timing included the entire per-proof reference pipeline, so it is recorded separately in [Signed.md](Signed.md).

| Stream | Master sibling bytes | Trial sibling bytes | Master queries | Trial queries |
|---|---:|---:|---:|---:|
| 2 | 19,066 | 19,185 | 1,021 | 1,034 |
| 3 | 19,126 | 19,053 | 1,023 | 1,030 |
| 4 | 19,060 | 19,096 | 1,021 | 1,031 |

The 480-byte narrower L0 payload, 59-byte disclosure and 16-byte difference in nonce packing give a net 405-byte saving before the sampled path difference in these three runs. There is no fold removal.

Stream 2 replay attempted to reuse a truncated working input. The driver now regenerates leaf data from the saved seed. Stream 3 reproduced 13 steps before a broken pipe in step 14. Stream 4 used a longer service socket timeout and reproduced all 15 prefix outputs, the master final output, the trial child and the trial final output byte for byte without the key. Service totals were 33 signatures, 33 replays, zero refusals, zero mismatches and zero live connections.

Both serialized proofs passed all three independent reader invocations on each stream. Statement, proof-body and trial disclosure mutations were rejected. Median master/trial Rust verification times in ms were 393.56/416.45, 465.61/397.65 and 293.47/296.74. The first two pairs ran with other work in progress. On the final pair the trial matrix matched the reference byte for byte. Its 84.9–100.3 µs update time covers writing the reduced coefficients only, excluding computing the values, loading and decoding the matrix and checking the proof.

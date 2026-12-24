# Packed terminal opening for #674

The [unary compression experiment](unary/README.md) runs one more ordinary Pure4 merge at step 16 and builds a separate opening on its private input. The certified release below remains the complete submission.

## Current 41-opening release

See the [release notes](YUKON.md) for the #939 CRT port on #946, domain sizes, build instructions and certification results. The fixed portion is 21,752 bytes. The historical measurements and configurations below predate this change.

## Previous 45-opening release (#946)

**The unmodified [16-step release run](integrated/README.md) produced a 45,226-byte final proof with 1,202 queries.** The signed file is 196,131 bytes. Secure replay reproduced all 16 outputs byte for byte and replayed all 31 signatures with zero refusals or mismatches. The interpreted Lean badge accepted it using the assembled submission. The portable four-core run took 5,077.512 s in total, including 350.947 s on step 16. These local times exceed the season limits. Only a Yukon evaluation can establish the frontier result.

[PackedCertified.lean](PackedCertified.lean) proves the certificate for the packed machine. The [456-module release](CERTIFICATION.md#certified-local-release) passed the full local `rf-cert final` check, including a 1,135.1 s cold build, 346.4 s kernel replay, gate, badge build and prover link. The resulting badge accepted the signed proof in three fresh processes with a 60.634 ms median. The scored entry and evaluator are unchanged.

The [#674 source](https://github.com/Layr-Labs/recursion.fast/tree/ce3abc6515a8e818858b22dbd99c5a7c0316f843/submissions/final) is archived into the build directory. It ships 859 Lean files, the three assembly tiers and circuit data. It omits the Rust prover used to produce them. This experiment takes the stack geometry, graded Merkle conventions and compact layout from that revision. The multipoint encoder, BEEP fold prover and replay reader come from this checkout's prover-src at 3d5149f. The [integration build](integrated/build.sh) patches the assembly to call the new opening. The evaluator is unchanged.

## Configuration

The original 45,802-byte estimate was a modeled median. Correcting the front by three bytes gives 45,805 bytes under the same model. Search ranges are fixed for reproducibility. The signed file is larger than the proof scored by the harness.

| Level | Dimension | Evaluation points | Nominal rate | Folds | Queries | Nonces tried |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 32,768 | 5,242,880 | 1/160 | 4 | 21 | 14 million |
| L1 | 2,048 | 3,145,728 | 1/1,536 | 4 | 14 | 10 million |
| L2 | 128 | 2,359,296 | 1/18,432 | 4 | 10 | 6 million |

## Native recursive front

[native.py](native.py) instruments a hash-pinned development copy of #674’s v2 assembly. [native.c](native.c) checks that the original child witnesses reproduce the captured header and every stack word. [native.rs](native.rs) uses the test driver’s public constant oracle key to commit to that stack and generate the six seed answers. The driver resumes the native sponge and typed proofs with those 96 bytes pending. It omits the two old WHIR claims, places the typed claim before the Frobenius claim, and uses the 120-bit profile’s ring threshold. The native batch consisted of 95 point terms and 1,468 lane terms. Its value matched direct evaluation on all 2²¹ entries.

Rust replayed the 213 queries through the end of the front, then continued the transcript through the three packed openings. [NativeReplay.lean](NativeReplay.lean) checks the expected verification key and statement against the child's test inputs and calls runSeq on the entire verifier trace. The 46,092 bytes include the front and the entire opening. The terminal verifier and the outer dispatch both consumed the exact trace in the Lean interpreter. This run did not check a service signature or use the compiled badge. This driver materializes files between stages and recomputes the commitment during development. Its wall time is unsuitable for the timed benchmark.

After building the prover, checking the Lean overlay and running capture.sh below, run the following in the same Nix shell. Set GLIBC_STATIC_LIB if static linking requires it.

```sh
taskset -c "$cores" bash "$p/native.sh"
# Reuse both exact child files for later iterations.
taskset -c "$cores" bash "$p/native.sh" --cached
```

## Results on the captured stack

[Three fresh-key runs](captured-measurements.txt) used the same #674 three-step test stack and an external point claim. The first 32 queries matched the Lean B verifier. The final column adds the 6,224-byte front to the measured opening. The test only executes the opening after the seed prefix.

| Run | Signed queries | Local s | Service s | Opening B | Projected final B |
|---|---:|---:|---:|---:|---:|
| 681 | 1,056 | 6.315 | 8.756 | 40,086 | 46,310 |
| 682 | 1,027 | 6.841 | 9.641 | 39,187 | 45,411 |
| 683 | 1,031 | 6.507 | 8.888 | 39,301 | 45,525 |

The median projection is 3,261 bytes below the 48,786-byte snapshot. One run exceeded 45,802 bytes. Three runs cannot establish a tail bound. The slowest opening leaves 5.359 seconds for the other work in a 15-second service request. The test excludes preparing the claim, constructing the recursive front, the last leaf, producing the signing trace and signing. The 48 ms badge and 450 s kernel targets are unmeasured for the replacement. The historical #674 results of 58.483 ms and 587.3 s were already above those targets.

## Synthetic measurements

The [raw run](measurements.txt) used eight pinned CPUs on the local i5-14500 and a fresh rf-oracle key. Fixture 676 produced the same 39,615 opening bytes with local and remote oracle evaluation. SIGN returned the same signature in replay mode. The strict signed file was 172,448 bytes, with 1,041 queries. The independent Rust reader checked the WOTS signature and consumed the entire trace without a key. Timings below exclude fixture preparation, reading the proof back, generating the signing trace and SIGN itself.

| Level | K | Rows | Draws | Search range | Payload B | Local encode / hash / search s | Service encode / hash / search s |
|---|---:|---:|---:|---:|---:|---:|---:|
| L0 | 32,768 | 5,242,880 | 21 | 14M | 16,094 | 3.340 / 0.428 / 0.275 | 3.267 / 1.036 / 0.712 |
| L1 | 2,048 | 3,145,728 | 14 | 10M | 10,891 | 1.111 / 0.292 / 0.194 | 1.226 / 0.652 / 0.603 |
| L2 | 128 | 2,359,296 | 10 | 6M | 7,438 | 0.581 / 0.210 / 0.132 | 0.622 / 0.517 / 0.358 |

Total PCS proving took **6.853 s local / 9.329 s service**. Two other fresh-key runs with the same layout gave 39,629 and 39,611 bytes, 6.915/9.374 and 6.872/9.532 seconds respectively. The fixed key fixture gave 39,863 bytes. Five bit flips, truncation and an appended byte were rejected. A separate one-core run of the Rust opening reader took 28.34, 26.90 and 24.22 ms, excluding signature verification. This measures a different implementation and workload from the compiled Lean badge.

[front.py](front.py) decodes #674's ShortFrontBDef.frontSpec up to the old batching nonce. It retains the header, sponge, typed and bus data, and corresponding packed nonce bits. It removes the original root and OOD group, which the opening replaces. The retained front is **6,224 bytes**, including the 20-bit ring nonce missed by the earlier estimate. The packed layout has 762 data words and 1,002 nonce bits, with six zero padding bits. Rust and Lean round-trip its 7,256 logical bytes. A schedule test with a constant oracle checked the 181 front queries, the starting 96 pending bytes and the final cursor. It does not test a valid witness.

| Fixture | Opening B | Projected final B | Local / service opening s | Margin to 15 s service target |
|---|---:|---:|---:|---:|
| Dense 676 | 39,615 | 45,839 | 6.853 / 9.329 | 5.671 s |
| Dense 677 | 39,709 | 45,933 | 6.470 / 9.477 | 5.523 s |
| [Point 678](point-measurements.txt) | 39,470 | 45,694 | 6.456 / 9.016 | 5.984 s |
| [Point 679](rotated-measurements.txt) | 39,408 | 45,632 | 6.262 / 9.200 | 5.800 s |
| [Dense 680](rotated-dense-measurements.txt) | 39,344 | 45,568 | 6.456 / 9.064 | 5.936 s |

Fixtures 676–678 used the original sequential order. Starting at 679, the prover folds physical bits 15–20, then 2–7. The seven middle variables remain for the factored dot product. [Address.lean](overlay/PackedAddress.lean) proves the permutation is bijective and preserves the sum, and identifies the last seven bits. The two orders have the same code parameters. Each fixture used a fresh key and synthetic inputs. They bracket the 45,802-byte model and are below the 48,786-byte frontier snapshot. The margin must cover the last leaf, front, signing and process overhead on the benchmark machine. This is a feasibility estimate. The real front changes all subsequent challenges, so the component sizes cannot predict an individual recursive proof. There is no measured whole-request, badge or official kernel time.

## Integration status

* The [development builder](compile_front.py) compiled all 859 original #674 modules with the profile selector changed from 96 to 120. [CheckBase.lean](CheckBase.lean) checks both cap values and prints the axioms of the unchanged theorem. The observed list was propext, Classical.choice and Quot.sound. This test reused 290 unchanged development modules. It covers the old WHIR terminal and does not provide a certificate for the replacement.
* [PackedFront.lean](overlay/PackedFront.lean) checks the header, binds the new root and six answers before the recursive challenges, runs the original sponge, typed, bus and ring phases and calls the new opening verifier. The old two OOD claims are absent. [front.rs](front.rs) implements the corresponding compact framing. The Rust commitment, binding and opening stages can run separately. The fixed-key fixture was byte-identical across the refactor.
* [PackedTranscript.lean](overlay/PackedTranscript.lean) replays the Fiat–Shamir chain, checks the nonce thresholds and folds, queries random points, restores the missing L2 lane, authenticates the three ragged trees and checks exact proof exhaustion. [PackedEquations.lean](overlay/PackedEquations.lean) propagates the live samples through the folds, including high-coefficient corrections and the two batching transitions. [PackedClaim.lean](overlay/PackedClaim.lean) evaluates the resulting equation using the front’s FClaim. It combines each trace-dual tensor into two normalized coordinates for four sets of 128 evaluations. [PackedDot.lean](overlay/PackedDot.lean) proves the factored implementation equals #674’s direct seven-variable sum under the expected dimensions. In particular, after removing the old OOD claims the order is typed plus the challenge times Frobenius. The compiled badge measurement above includes this evaluator.
* [PackedVerifier.lean](overlay/PackedVerifier.lean) routes terminal proofs to the packed front. It proves the query bound, preservation of the inner path and a completeness lemma conditional on using the inherited witness-sending prover. [InnerReplay.lean](InnerReplay.lean) ran the contract badge check on a #674 signed first step with this verifier. It accepted 129,448 bytes and 1,226 signed queries. This is a development check of the unchanged inner path. On the local v2 CPU path the original first request took 164.213 s, including 31.046 s in commitment, 127.700 s in tree sumcheck and 5.239 s in opening. These times cannot be substituted for an official Zen 4 measurement.
* [TreeReplay.lean](TreeReplay.lean) uses the fixture header value and the contract’s runSeq. The standalone fixtures matched the independent dense Rust projection. The point tests also checked the exact projected functional with #674’s pcF in Lean and rejected a reversed point. The Rust differential-test scalar is outside the wire and is never read by the terminal verifier. The Lean driver rejects five byte mutations, truncation, extension and a shortened trace. Signature checks run separately in Rust.

## Checked components

* [bridge.rs](bridge.rs) consumes 2²¹ embedded GF(2³²) elements in 64-bit slots, matching the B prover’s commitment call. It packs four of them per extension coefficient. Tests compare all coefficients with a direct tower expansion and a separate coordinate-table implementation. All 64 Rust basis constants match #674’s Lean encoder.
* [PackedTower.lean](overlay/PackedTower.lean) specializes the [trace-dual proof](overlay/PackedDual.lean) and [linear identity](overlay/PackedBridge.lean) to #674’s fields and generators. [PackedDecode.lean](overlay/PackedDecode.lean) proves both inverse identities for the actual permutation. Every candidate vector of extension coefficients defines a unique subfield stack. This is the algebraic decoding step, still separate from extracting a candidate from the oracle log.
* [PackedBatch.lean](overlay/PackedBatch.lean) relates the executable initial target to the four coefficients. For a fixed decoded candidate, fixed weights and any three prior answers, a false target passes at most three extension-field challenges. The paid_batch_bound theorem counts these challenges including the independent 64-bit threshold lane in #674’s ground draw. [PackedTensor.lean](overlay/PackedTensor.lean) proves the normalized pair of coordinates gives the four dual weights in characteristic two. The full accepted-transcript reduction to these lemmas is open.
* [tree.rs](tree.rs) uses a complete binary heap with two leaf depths, #674's high-word trimming, five-byte tags and tree-indexed node identifiers. The first draw skips the threshold lane. Short-range selection scores only passing draws and falls back to the first success if the range is empty. The verifier reconstructs the sixteenth L2 lane before hashing. [Sampler.lean](Sampler.lean) proves the index range and preimage bound for multiply-high sampling.
* [Parameters.lean](Parameters.lean) checks integer ceilings for position draws, retention, pruning, seed masses, price and load bounds. [bands.py](bands.py) generates the original integer RawBand.check with repriced trial fees. All 74 bands and three coverage chains check with Lean's kernel. The [reuse checks](CERTIFICATION.md) transport those certificates to a joint bound on independently sampled digest tables. The domain probability bound extends to adaptive table revelations. The fold transcript still needs its own reduction. In particular, the 20-point allowance and additive treatment of ambiguous rows are assumptions.
* [profile674.py](profile674.py) imports the current contract and uses the pinned definitions to confirm the published 96-bit cap is insufficient, the 120-bit width checks hold, and the original shape rejects a four-fold L0 even with arbitrary rate exponents. The original shape also expresses dimensions as powers of two.

## Capturing the B stack

[capture.py](capture.py) checks the hash of the v2 assembly and inserts a callback at the B commitment call in a development copy. [capture.sh](capture.sh) runs the archived three-step driver with test signatures in an isolated work directory and stops at that call. The native stack is 16 MiB. The callback also exports the logical 840-byte header. The development driver takes about nine minutes on this CPU. Reuse an existing capture to repeat the independent oracle runs. The test binary must stay out of the submission.

```sh
# Set GLIBC_STATIC_LIB to the directory containing libc.a when required.
taskset -c "$cores" bash "$p/capture.sh"
taskset -c "$cores" bash "$p/check_capture.sh" service/target/release/rf-oracle
```

[check_capture.sh](check_capture.sh) uses a multilinear test claim on the captured values. Lean reconstructs the header using the compact codec, checks its internal format and compares the first 32 oracle queries through the six seed samples. A mutated commitment must fail. After this prefix, the standalone opening uses an externally computed test target and omits the recursive front. The missing front would change the later challenges. This test cannot establish recursive acceptance.

## Packed certificate and assembly

[PackedCertified.lean](PackedCertified.lean) closes the packed theorem, including adaptive commitment binding and machine extraction. See [certification and profiling](CERTIFICATION.md) for proof dependencies and the scope of each measurement.

The [integrated prover](integrated/README.md) links the #674 front and packed terminal into one executable. Run `python3 submissions/final/packed674/stage.py --release` after building the inputs to create a fresh, cap-checked entry under `.lake/674work`. Its `entry/` directory holds the claim, Lean submission and assembly. The diagnostic modes omit the final certificate.

## Development archive

Run `bash submissions/final/packed674/bundle.sh` to produce `.lake/674work/packed674-dev.tar.gz`. The archive contains this directory and the two pinned input trees as separate tar files. It excludes generated binaries, proof files and keys. To use it, extract in a clean development checkout at 3d5149fbee10d5ccc9f4071c217c8fde5c576aea, set `export PACKED674_INPUTS="$PWD/inputs"`, then run the checks below. The builder checks both SHA-256 digests before extraction. It still requires the checkout’s Lean dependencies and offline Cargo cache. The archive is for reproduction and does not implement a Yukon entry.

## Reproduce

Run at repository root in the Nix development shell. The build looks for the pinned commit in .lake/upstream. Set BASE_REPO to another local clone containing that commit if needed. A configured Lake environment or LEAN_PATH pointing at the built contract and Mathlib dependencies is required for the theorem checks.

```sh
p=submissions/final/packed674
ps -eo pid,etime,rss,comm --sort=-rss | head
bash "$p/build.sh"
bash "$p/check.sh"
bash "$p/check_front.sh"
export LVM_THREADS=8 LVM6_WIDE_SERVICE=8
cores=0,2,4,6,8,10,12,13
stage=.lake/674work
bin=$stage/src/target/release/examples/packed674
TAMPER=1 taskset -c "$cores" "$bin" 674 "$stage/a.bin"
LVM_THREADS=1 VERIFY_ONLY=1 taskset -c 0 "$bin" 674 "$stage/a.bin"
ps -eo pid,etime,rss,comm --sort=-rss | head
cargo build --manifest-path service/Cargo.toml --release --locked --offline -j2
taskset -c "$cores" python3 "$p/replay.py" service/target/release/rf-oracle 680
bash "$p/check_tree.sh" "$stage/local.bin.signed" 680
python3 "$p/front.py" "$stage/local.bin"
POINT_CLAIM=1 taskset -c "$cores" python3 "$p/replay.py" service/target/release/rf-oracle 679
POINT_CLAIM=1 bash "$p/check_tree.sh" "$stage/local.bin.signed" 679
python3 "$p/front.py" "$stage/local.bin"
```

CPU IDs and build flags are host-specific. The archived source, generated arithmetic files, test binaries and signed files stay under .lake/674work. The service uses a fresh key on each run, so proof lengths vary.

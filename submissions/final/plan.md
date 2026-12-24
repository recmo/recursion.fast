# Unary BEEP compression

## Iteration and final packaging

**Reserve clean builds and `rf-cert final` for final submission packaging.** Do not queue them automatically after a development check passes.

- During development, reuse the Lean build cache. Check changed modules first, then incrementally rebuild their dependents through `Solution` before selecting a release.
- For terminal changes, reuse a signed intermediate fixture under its original verification key and use a separate development oracle for the outer proof. Regenerate the fixture when the intermediate format or relation changes. Use shortened streams for integration checks.
- Rank schedules with the exact PMF and first-eligible nonces. Measure optional grinding on promising configurations. Keep development timings separate from certified results.
- Once the configuration is selected, package the exact Lean sources and native assembly. Run clean certification on that archive, then validate the linked prover and certified badge with the full release checks below. If packaging fails, return to incremental checks before packaging the corrected submission.

## Progress

Work is on `codex/unified-whir-unary`. The [implementation notes](packed674/unified/README.md)
give the test commands and measurements. [Yukon accepted candidate 42](packed674/unified/Release1053.md)
on the final-proof-size track. All 16 steps and 31 signatures replayed.
The official proof was 40,337 bytes with a 61.965 ms verifier median.

### Phase 1 — Witness and extraction feasibility

- [x] Preserve the certified baseline and verifier optimizations on `codex/packed41-compression` through `308157c`.
- [x] Run the timed stream through step 15. The 258,655-byte accumulated child and 350,431-byte leaf produced a 609,160-byte witness and a 613,952-byte signed file. The embedded accumulated proof matched step 14 byte for byte.
- [x] Check both children and the checkpoint with the certified baseline badge. The wrong statement and altered child were rejected (`181c8da`).
- [x] Prove the shared replay and projection lemmas, including left-first selection for equal statements. Prove preservation of prior recursive acceptance (`844d59f`, `c5f649f`, `f7646c2`).
- [x] Run the extended Lean verifier against the recorded key and signed checkpoint. It accepted step 15 and rejected step 14 for the same 609,160-byte proof.
- [x] Complete the 15-step secure replay. All 15 files matched. The service replayed 29 signatures with zero mismatches and zero refusals. Local request totals were 3,046.041 s timed and 3,507.492 s secure.
- [x] Repeat acceptance with the final certified submission and key. The 16-step certified badge accepted C, D and A and rejected the wrong statement and changed child.

### Phase 2 — Cost model and prototype

- [x] Check the 22-variable layout and opening schedule. A synthetic walk reproduced 166,408 proof bytes, 1,585 queries and 278,999 trace bytes. It correctly failed the arithmetic decision. These are intermediate format sizes.
- [x] Generate and test the authentication rows for one trace, one signature and three statements (`bd7d41c`).
- [x] Prototype the shared arithmetic opening and prove direct fixed-address link checks. Direct links save 37,048 cells. The prototype uses 293,324 cells before final wiring and packing. Four Keccak states exceed the 20-bit budget by 60,517 words. Continue with 21 bits for the first proof.
- [x] Measure the [specialized terminal prototype](packed674/unified/terminal/README.md). It uses 293,408 cells versus 397,441 in the two original circuits, 310,609 rows, and 2,104,722 matrix entries. Six states occupy 796,816 K words, leaving 251,760 on the 21-bit stack. Even three states exceed 20 bits by 80,528 words with this placement.
- [x] Prove that the public header binds F given the three typed links. Check 2,501 private Keccak rows plus 59 padding rows. Prove the typed trace and signature input views equal the recovered packet.
- [x] Measure [compiled matrix evaluation](packed674/unified/sparse/measure-matrix.md) on candidate 30. The first call took 6.190 ms, followed by a median of 5.977 ms over 30 calls. All 31 matched the reference. Badge startup through warm-up took 13.141 s on CPU 19. The signed candidate 29 terminal took 41.771 ms median on CPU 0 against 59.890 ms packed and 68.669 ms joint. Candidate 30 signed terminal timing is tracked separately in Phase 5.

### Phase 3 — Unified WHIR

- [x] Implement the common commitment, interactive reductions, shared opening, executable verifier and dispatch. Check arithmetic refinement and interactive recovery in Lean (`fafee57`, `539168f`, `c5f649f`).
- [x] Strengthen interactive recovery to retain the opening rounds and tail events. Prove that any close stack satisfying the batch is the pinned joint witness. This still requires the real-log and machine proofs.
- [x] Implement the bounded decoder and prove conditional machine execution with all legacy decoder branches counted. The terminal must satisfy `TerminalOk` and fit 487,841 statements (`f7646c2`).
- [x] Prove that the machine expands all 2^22 committed rows from 194 words to 256 extension-field slots, matching the shared opening oracle. The proof checks zero padding and preservation outside the buffer ([UnifiedExpand.lean](packed674/unified/UnifiedExpand.lean)).
- [x] Prove that accepted verifier walks on the actual log match the decoder’s event sources and both commitment offsets. Verify the machine reads for 194-word and 64-word rows. The front-end theorem still requires matching opening events and exclusion of state collisions.
- [x] Prove the eight-fold and five-fold opening offsets and connect opening evidence to the values loaded by the machine ([UnifiedSegment.lean](packed674/unified/UnifiedSegment.lean)). This is conditional on the event history and no state collision.
- [x] Prove both levels of machine descent and identify all 256 decoded columns with the unique joint witness ([UnifiedDecode.lean](packed674/unified/UnifiedDecode.lean)). This uses the interactive recovery event, event correspondence and no state collision.
- [x] Prove the decoder emits the signed children for A and the raw blocks for B, choosing A when equal. Check both static guards in the verifier. The [decoder theorem](packed674/unified/UnifiedDecoderSound.lean) establishes the requested relation under the submission’s own acceptance predicate, conditional on real-log recovery and no state collision.
- [x] Prove that the full machine selects the new decoder for accepted unified proofs in the contract domain. Outside it, recover the key from the verified header and prove the search branch correct under the same real-log hypotheses ([UnifiedEntry.lean](packed674/unified/UnifiedEntry.lean)).
- [x] Prove real-log recovery for the unified verifier ([UnifiedLogSound.lean](packed674/unified/UnifiedLogSound.lean)). Under the collision and potential thresholds the complete machine entry returns a valid witness for every verification key. Lean checked the 1,895 × 2^-139 per-query drift bound for this branch.
- [x] Prove that legacy and unified transcript queries are disjoint and combine their error budgets under a zero-drift condition for the terminal verifier.
- [x] Prove zero terminal drift at unified transcript queries and combine the three charges ([UnifiedTerminalLaw.lean](packed674/unified/UnifiedTerminalLaw.lean)). All 17 affected baseline modules rebuilt with the guarded scheduler.
- [x] Prove the full verifier query bound and perfect completeness for every key and witness. Reduce knowledge soundness at 2^-128 per query to extraction for the other dispatch cases ([UnifiedSecurity.lean](packed674/unified/UnifiedSecurity.lean)).
- [x] Prove extraction through the combined machine for witness-sending, ordinary and previous joint formats. Lean checked [UnifiedCertificate.lean](packed674/unified/UnifiedCertificate.lean) for a terminal decoder satisfying the recovery theorem, resource bounds and size limit of 487,841 statements. Phase 4 tracks the terminal obligations.
- [x] Generate a single unsigned argument from the real step-15 checkpoint and a fresh 4 MiB test leaf using the [native prover](packed674/unified/witness/README.md). The shared opening and all three reductions produced 166,408 proof bytes and a 278,999-byte trace with 1,585 queries. The isolated test took 43.220 seconds on four local workers.
- [x] Sign J once through the real service on a [shortened development stream](packed674/unified/README.md#local-test-of-the-signed-intermediate-argument). The timed request produced 450,199 signed bytes in 45.299 local seconds. The five requests used eight signatures with zero refusals.
- [x] [Audit](packed674/unified/audit_stream.py) the five-step intermediate test. All files and eight signatures replayed. The request producing J took 45.299 s timed and 61.628 s secure. This fixture ends before BEEP.
- [x] [Check the signed intermediate](packed674/unified/check_joint.py) from the shortened stream against the two independently reconstructed statements. Both the Lean interpreter and the development badge accepted exactly the same 450,199-byte file for A and B and rejected F. The badge also rejected an altered argument under both A and B. These are intermediate checks, separate from terminal verification.
- [x] Produce the private native step-16 argument and sign its trace once. The certified terminal verifies one replay for A and B. Direct tests of both projections use the separate signed intermediate fixture, as the full stream exports only F.

### Phase 4 — Unary BEEP

- [x] Prove the outer emitter writes the node witness with two copies of J. Reconstruct the synthetic proof byte for byte from the ordered trace (`e8fa5b5`).
- [x] Prove that the emitted digests match the reconstructed header and that one authenticated replay establishes the node relation ([UnifiedBinding.lean](packed674/unified/UnifiedBinding.lean)).
- [x] Prove the accepted node output occupies 112,559 words including both copies. The standalone emitter uses 15,432 statements and 3,497,228 machine steps, with a conservative output bound of 115,407 words ([UnifiedEmitBudget.lean](packed674/unified/UnifiedEmitBudget.lean)).
- [x] Prove that the fixed trace always has 1,585 queries of at most 8,304 bytes. Derive the proof size bound from the parsed packet and successful replay ([UnifiedPacket.lean](packed674/unified/UnifiedPacket.lean)).
- [x] Instantiate the outer extractor and prove its resource bounds. With the 6,208-byte front the terminal decoder uses 454,013 statements. The complete machine uses 1,014,748, leaving 33,828 under the cap. [UnifiedOuter.lean](packed674/unified/UnifiedOuter.lean) proves recovery of both copies of the signed packet conditional on terminal circuit correctness.
- [x] Prove that the typed cells and sponge relation give the exact signed trace digest and all 449 signature and statement hash inputs ([UnifiedDigest.lean](packed674/unified/UnifiedDigest.lean)). Check the direct links, padding, proof-of-work bounds and the two GKR endpoint identities over 3,712 active rows.
- [x] Prove both endpoint claims equivalent to the two physical stack evaluations, including continuation reads and public padding on all 32 conjugates ([UnifiedPhysical.lean](packed674/unified/UnifiedPhysical.lean)). Check the signed header and both statement rows. The specialized matrix passed all cell aliases and auxiliary checks with 2,104,722 entries. An efficient compiled evaluation of the new weights is still needed.
- [x] Prove one typed evaluation reduces to a scalar stack claim and 13 packed bit planes. Batch both sponge endpoints and the bit planes with the certified quadratic error bound ([UnifiedClaimBridge.lean](packed674/unified/UnifiedClaimBridge.lean)). Prove the signed packet parses and links to the public header ([TerminalParse.lean](packed674/unified/TerminalParse.lean)).
- [x] Round-trip the native typed matrix from 50,592,840 to 5,842,874 bytes and check the packed stack weights against direct evaluation. The mismatched-key fixture failed precisely the four key-binding rows. A positive signed fixture and complete native sponge proof are pending.
- [x] Prove [Grid.frontSpec](packed674/unified/UnifiedGridSpec.lean) for a single physical stack, one sponge reduction, one 20-variable typed matrix, a shared Frobenius batch and a single ring switch. The executable verifier and BEEP opening integration remain pending.
- [x] Prove [terminal acceptance](packed674/unified/TerminalAcceptance.lean) from the signed packet cells and the arithmetic replay obligation. The portable six-segment GKR test reproduced 4,000 bytes and 102 queries on a synthetic stack. Lean matched both claims and all 3,200 weights and rejected a modified transcript.
- [x] Prove that the [executable typed phase](packed674/unified/UnifiedWireFast.lean) implements the 20-variable zerocheck and 21-round wiring reduction for a checked matrix evaluator.
- [x] Prove [Grid.fast_twin](packed674/unified/UnifiedFrontFast.lean) for the full single-matrix executable front, assuming checked matrix evaluators. The direct finite sums in the reference weights still need efficient evaluation. Lean accepted the real signed packet’s 1,872-byte typed reduction and rejected a modified round and plane.
- [x] Generate a [native terminal fixture](packed674/unified/terminal/open.md) from the signed development J. The unsigned outer proof measured 43,379 bytes with 1,162 queries. Native opening checks and independent reconstruction of the first 211 queries passed. This is 2,419 bytes over 40 KiB and has no certified verifier timing.
- [x] Kernel-check the [unary codec](packed674/unified/UnifiedCodec.lean) layout of 6,208 packed bytes, 989 nonce bits and 7,224 logical bytes. Lean replayed all 211 prefix queries from the native fixture and rejected six byte changes and three padding errors. [TerminalBatch](packed674/unified/TerminalBatch.lean) reduces the arithmetic obligation to the shared opening.
- [x] [Replay all 1,162 terminal queries in Lean](packed674/unified/check-codec.sh), authenticate the paths and reject an altered sibling. The diagnostic discards the returned equation and does not establish acceptance. Prove the [padding evaluator](packed674/unified/UnifiedPadOpt.lean) only needs row 2051 and the [plane evaluator](packed674/unified/UnifiedPlaneOpt.lean) only needs the 13 occupied pages.
- [x] Prove [grid_checked](packed674/unified/TerminalSound.lean) for the full single-argument circuit, including the common opening, trace authentication and signed replay. Staging this theorem against the actual terminal dispatch remains pending.
- [x] Prove the [optimized unary evaluator](packed674/unified/UnifiedOptimized.lean) equals its reference implementation. The [checked matrix](packed674/unified/UnifiedInstance.lean) and [live projection](packed674/unified/UnifiedLive.lean) bind it to a single typed layout.
- [x] Link a [single static prover](packed674/unified/terminal/package.md) for all 16 requests. Its nine assembly files occupy 198,431,151 bytes. The local timed and secure stream test is underway.
- [x] Prove [terminal wiring](packed674/unified/TerminalWiring.lean) for a single replay and one signature. The semantic overlay built through Solution with the previous layout. The [repacked reader](packed674/unified/repack.py) matched all 2,283 slots, 334 chain targets and three seed roots on the native fixture.
- [x] Check the semantic changes and new layout together through Solution in a targeted build. The wider dependency check exposed a stale decoder count, corrected in [UnifiedFinish](packed674/unified/UnifiedFinish.lean). All 135 affected candidate 3 modules then passed.
- [x] Check the [shared-domain proposal](packed674/unified/README.md#shared-evaluation-domains) against the current proof. [Lean](packed674/unified/DomainPrefix.lean) rules out independent layer exchange for overlapping prefixes. Keep independent domains until a different knowledge bound is proved.
- [x] Prototype a [sparse page layout](packed674/unified/sparse/README.md) independently of the release. All 32,768 tested first-layer rows restored the original hash inputs and answers. The 17/12/10 transport saves 1,088 row bytes plus 120 bytes when the nonces fit. The full certification remains outstanding for this variant.
- [x] Generate a signed dense final proof on the shortened stream. It took 47.706 s locally and used 43,282 proof bytes, 1,159 queries and nine signatures across five requests. All five files and nine signatures replayed with zero mismatches or refusals. Local totals were 784.469 s timed and 707.872 s secure. The secure final request took 35.397 s. The dense badge check remains pending.
- [x] Generate an offline [17/12/10](packed674/unified/terminal/short_schedule.py) sparse proof from a genuine signed J. It measured **40,492 bytes** after packing, 41,700 bytes logically and 1,118 queries. Lean matched the restored wire, 2,283 slots, 334 chain targets and three seed roots. This outer proof used a local oracle and is unsigned.
- [x] Connect the [sparse dispatch](packed674/unified/sparse/SparseDispatch.lean) and bounded extraction in a targeted build through Solution. The extractor reads the physical tape and proves the relation using the restored argument. The machine uses 1,016,406 statements with 32,170 spare. The staged 623 Lean modules (31,056,153 bytes) passed the source rule.
- [x] Prove [single-buffer decoder equivalence](packed674/unified/sparse/SparseFast.lean) for all byte arrays. Check the optimized dispatch and fallback, including statement membership and exact replay. The revised 624-file stage passed the source scan. The decoder and guards alone averaged 0.132 ms in the interpreter.
- [x] Implement [deterministic final-layer stopping](packed674/unified/sparse/Transport.md) with a 1,200-million-trial last window. The release Rust fixture compiled. The budget tests accept 40,959 bytes and continue searching at 40,960. The 40,492-byte measurement used the earlier fixed window.
- [x] Diagnose the development verifier on the 40,492-byte offline fixture. The original sparse replay was still running after two minutes. CPU samples showed repeated construction of the Frobenius and lane tables. [Materialize the columns](packed674/unified/sparse/SparseBank.lean) and [cache the opening tables](packed674/unified/sparse/SparseTables.lean) with Lean proofs of equality. Check the integrated `Captured.sparseOut_eq` proof.
- [x] Run the [compiled replay diagnostic](packed674/unified/sparse/check-replay.sh) on the unsigned 40,492-byte fixture after table materialization. The development verifier accepted F on all three runs and rejected A and a truncated trace. Median replay was 215.648 ms, excluding file parsing and signature checks. Matrix evaluation accounted for 517 of 892 CPU samples.
- [x] Recheck the unsigned 40,492-byte fixture after caching both high equality kernels, 32 periodic state windows and Frobenius powers. The development gate passed. Replay accepted F three times (97.997, 104.492 and 97.598 ms), rejected A and a truncated trace. The **97.997 ms** median still exceeds 44.755 ms before authentication and file parsing.
- [x] Prove [cached projection equivalence](packed674/unified/sparse/SparseCached.lean) and check the integrated front after factoring the typed windows. The optimization generates all 32 inverse Frobenius rows of the two claim points and the plane weights before evaluating the four twisted points.
- [x] Check [message and continuation factorization](packed674/unified/sparse/SparseMessage.lean), [signature bands](packed674/unified/sparse/SparseSignBand.lean) and cached plane coordinates through the Lean front. They follow candidate 12 and need a new compiled timing.
- [x] Recheck the corrected candidate 13 development overlay on the offline 40,492-byte proof. The development gate passed. Three replays took 66.273, 65.586 and 65.910 ms. F passed, A and the truncated trace failed. The **65.910 ms** median excludes file parsing and final signature checks.
- [x] Check the factored state rows and cached end-of-stream reads through the integrated Lean front. All 32 conjugates now reuse the four padded reads for each active input lane. The original function handles indices outside the cached range.
- [x] Measure candidate 16 on the same offline fixture with the development gate. The 40,492-byte proof replayed in 57.495, 53.668 and 53.494 ms. F passed, A and the truncated trace failed. The median fell 12.242 ms from candidate 13. It still exceeds the local target by 8.913 ms before parsing and signature checks.
- [x] Measure the signed sparse proof after 16 timed steps. **40,711 proof bytes**, 249 below 40 KiB. The 180,895-byte signed file has 1,125 queries and SHA-256 `6f2145321291ef9400f08dbacf0bcf95f0cb3284eeb552ba443b7c45e6196805`. The service issued 31 signatures with zero refusals. Step 16 took 789.272 s locally (16.575 s projected, 3.425 s margin). All 16 steps took 3,452.783 s (17.954 s projected). The projections use ratios.csv and are unofficial.
- [x] Generate [exact integer sibling-byte histograms](packed674/unified/sparse/merkle_pmf.py) for all three production trees. Exhaustive small trees, independent first moments and the offline opening costs passed. The [stopping model](packed674/unified/sparse/windows.md#distribution-with-deterministic-batch-stopping) predicts 40,959 p95 bytes with the deployed cutoff. A 40,800 cutoff gives 40,892 p95 bytes at 11% more mean trials. These are estimates under independent oracle draws.
- [x] Compute [first-eligible expected bytes](packed674/unified/sparse/first_eligible.py) using the raw PMFs. The three sibling means are 9,367.435868, 6,505.969461 and 5,268.292152 bytes. Adding 20,016 yields **41,157.697481 expected proof bytes**. All eight PMF tests passed, including exact agreement with a logarithmic-time first moment on 1,008 small cases and three production trees.
- [x] Measure candidate 29 on the signed 40,711-byte proof in three fresh processes. On CPU 0, used for the previous baselines, the checks took 44.049, 41.771 and 41.754 ms (59.733 ms projected median). On CPU 19 the median was 64.569 ms (92.334 ms projected). Both sets accepted F and rejected both canaries and a changed opening. The certified badge accepted C, D and the 613,952-byte step-15 checkpoint, then rejected a wrong statement and a changed child.
- [x] Evaluate drawing one random Reed–Solomon evaluation domain per terminal BEEP proof. Use nested prefixes for L0, L1 and L2 and reuse point-dependent CRT product trees where possible. Keep Fiat–Shamir challenges and opening positions separate. At the 41-opening baseline sizes, this would reduce domain generation from 14,942,208 to 8,388,608 point slots (43.9% fewer oracle requests at four points per digest).
  - [x] Check where the Lean proofs rely on independent domains. [Two required lemmas fail for shared prefixes](packed674/unified/sparse/SharedDomains.md), so the release keeps independent tags. The remaining work is conditional on revisiting this design. Prove the knowledge error and extraction bounds for correlated levels before adopting shared prefixes. Keep the native encoder, verifier and extractor consistent on domain queries.
  - Deferred after the failed proof obligations. Compare domain queries, preprocessing time, peak memory, timed proving and secure replay against independent domains. Verify byte-identical timed and secure outputs and measure final proof size and verifier time.
- [x] Implement an exact probability mass function (PMF) for Merkle multiproof sibling bytes using the revealed-node recurrence in [Merkle Multi-Proofs](https://xn--2-umb.com/25/merkle-multi-proof/) (16 October 2025).
  - [x] Model the 17/12/10 opening schedule with replacement, duplicate positions, 29–31-byte siblings, the uneven L2 tree and the actual 40-bit position mapping. Validate against exhaustive small trees, native proof traces and the [existing simulations](packed674/unified/sparse/windows.md).
  - [x] Use the PMF to compute expected sibling bytes at the first eligible nonce for each layer. Defer comparisons of optional Merkle grinding windows and stopping rules until the Phase 5 code parameter search is complete.

### Phase 5 — Release

- [x] Stage the development Lean dependency closure with [package.py](packed674/unified/package.py). The initial 527 modules occupy 30,575,116 bytes, leaving 2,979,316 bytes before adding the terminal wiring proof. The six generated modules and guarded scheduler matched the targeted check byte for byte.
- [x] [Stage a full candidate](packed674/unified/package.sh) with the native assembly, generated Solution, file checksums and a timestamp-normalized archive. Candidate 3 includes the corrected size theorem and shared projection tables. All file hashes match. The 602 Lean files occupy 30,961,656 bytes and nine assembly files occupy 198,431,151 bytes.
- [x] Exercise the [three-process checker](packed674/unified/check_final.py) on the certified baseline. The fourth process rejected both harness canaries and a mutated opening. Unified badge results remain pending.
- [x] Stage candidate 4 with [prepared state and message projections](packed674/unified/UnifiedDotPrepared.lean). Verified the archive after extraction against its file manifest. The 604 Lean modules occupy 30,973,055 bytes. Archive SHA-256 is `ee76bea54d4817934dc105fcfe8259b827879255d7ee2976f4dd8322053f55f3`.
- [x] Pass the official source scan for candidate 5. The scanner flagged two local hypotheses named `init` in candidate 4. Renamed both and added the scan to packaging. Candidate 5 uses the [single-pass matrix](packed674/unified/UnifiedDotDirect.lean), contains 607 Lean files (30,987,065 bytes) and passed archive verification. SHA-256 is `a72a9cf3b3cb6ae56419ade3ce5243fe280e6af0153700cd7df5d5d5d4f9fd6e`.
- [x] Add sparse native and Lean packaging with a wire check for both CPU tiers. A dense prover paired with the sparse stage was rejected. The optional [bundler](packed674/unified/sparse/bundle.py) reduced 624 modules to 541 and the longest Solution dependency chain from 177 to 131 modules. All three graph tests passed and the bundled source scan reported zero findings. Kernel checking of the bundles is still pending.
- [x] Run a clean `rf-cert final` on dense candidate 5. **Rejected at the 1,200 s cold-build limit** with 524 build entries and no reported Lean errors. Kernel replay, gate, badge and link did not run. The old joint certificate remains the last complete baseline.
- [x] Compile and statically link both sparse CPU tiers with the [new stopping rule](packed674/unified/sparse/windows.md). Nine assembly files occupy 198,541,129 bytes, the largest 39,987,477 bytes. Local linking took 4.366 s and produced a 49,529,584-byte static binary. The fresh 16-step stream has started setup.
- [x] [Stage the compact sparse archive](packed674/unified/sparse/README.md). Candidate 6 exposed a missing import after rescheduling. Candidate 7 includes that import, independent band checks and the smaller grid. The 26 scheduling checks and eight band and index checks passed. The source scan reported zero findings and all archive checksums matched. The 547 Lean modules occupy 30,963,202 bytes. Archive SHA-256 is `c931754c80d5c691863ce80e023df9b880a4142c8026f6fdb698723fe8eb8e2e`.
- [x] Rebuild 150 affected modules through Solution in the compact development overlay. The development gate passed with 88,972 constants in the theorem closure and only `propext`, `Classical.choice` and `Quot.sound`. The development badge linked. This check uses the unpruned index and band proofs. Candidate 7 includes five changed or additional sources that passed separate checks.
- [x] Run a clean `rf-cert final` on sparse candidate 7. **Rejected at the 1,200 s cold-build limit** with 16 submission modules still missing compiled objects. The source scan passed. No subsequent certification stages ran.
- [x] Stage candidate 8 with [earlier cost checks](packed674/unified/sparse/earlycost.py) and [exact component sizes](packed674/unified/sparse/exactsizes.py). The old decoder totals 434,900 statements and the combined decoder totals 560,651. The source scan, manifest and staging comparison passed for all 554 Lean modules (30,963,338 bytes). Archive SHA-256 is `ef7e5cf72abbac800a1ec951235505fd64677e6821a4f411053b66bc5e7904f5`.
- [x] All 128 affected modules of candidate 8 rebuilt through Solution. Withheld the clean run after the development timing exposed repeated work. Candidate 9 adds materialized columns, opening tables and [shared startup rows](packed674/unified/sparse/share_rows.py). All three changed modules compiled in the development overlay. Source scan and manifest passed for 555 Lean modules (30,979,369 bytes). SHA-256 is `fe8961230abbf6de2e20040190ced079e6c4e5ae16a1b975edf711719ab8715d`.
- [x] [Split three independent extractor sections](packed674/unified/sparse/earlyframes.py) and simplify the last field of the packet proof before applying the projection equality. The original and revised sections passed targeted Lean checks. The packet module used 8.99 s of user CPU after the change, down from 32.90 s in the preceding profiling trial. These timings are diagnostic.
- [x] Stage candidate 11 with the revised matrix evaluator, periodic state tables, Frobenius bank and build changes. All eight changed or new files matched the individually checked sources. The scan passed for 558 Lean files (30,989,975 bytes). All files verified after archive extraction. SHA-256 is `7c3d6ca0959ca78264d524b440f92f58b0706b07dc7b81b43b9b42f03dc21a23`.
- [x] Verify candidate 12 after extraction and start clean certification with native assembly. The source scan reported zero findings for 559 Lean files, 31,001,008 bytes. Archive SHA-256 is `6c4d66eee9d63ecfee2a86b76e10f57db9303056b2b34442f832cd2920d7ce94`.
- [x] Run clean `rf-cert final` on candidate 12. **Rejected at the 1,200 s build limit** with 36 of 559 submission modules missing compiled objects. There were no Lean errors in the log. The comparator, gate, badge build and prover link did not run.
- [x] Verify candidate 13 after extraction. The scan passed for 560 Lean files (31,022,956 bytes). The [paired evaluator](packed674/unified/sparse/SparsePhi.lean) combined 583 two-atom runs into 73 intervals. All 16 synthetic comparisons agreed, with medians of 13.44 ms before and 12.88 ms after. The [column bank](packed674/unified/sparse/SparseBank.lean) matched on 30 synthetic comparisons, with medians of 7.01 ms before and 5.73 ms after. These are isolated diagnostics. Archive SHA-256 is `f1c05e6f506937b262ebf039f83e3971b0a148e500ebcd01c92bff5fc28573cf`.
- [x] Correct candidate 13's missing paired-evaluator rewrite in the sparse capture proof. Recheck the combined front in the development overlay. The original candidate 13 archive is superseded.
- [x] Verify candidate 14 after extraction. The source scan passed for 469 Lean files (31,028,500 bytes). [Combining adjacent proofs](packed674/unified/sparse/broad.py) saved 90 modules. [Explicit lane indices](packed674/unified/sparse/lane_index.py) reduced the profiled descent module from 109.43 s to 36.88 s of user CPU. [Shared cost proofs](packed674/unified/sparse/share_cost.py) checked in 1.33 s and 1.70 s of user CPU for JointXBudget and UnifiedCombined respectively. Archive SHA-256 is `fcf28a6e1a914c72f784435e3c4f774b515e32df79d3800449201aad95f701b6`.
- [x] Diagnose candidate 14's clean-build rejection. Combining PackedBundle0037 with LvmDecideBase brought field-specific definitions into unrelated modules. Keep those modules separate in candidate 15 and recheck all four affected modules and seven dependencies. All passed. The source scan passed for 471 files and 31,026,614 Lean bytes. Archive SHA-256 is `6eca828a1fde6804339db25526e4d27f984561df2d9b8ffac0d051ece18b59c3`.
- [x] Stage candidate 16 with [matrix tables in traversal order](packed674/unified/sparse/locality.py). All 17 isolated test points matched. Median CPU time for the two matrix routines fell from 26.694 to 22.243 ms, with 83.7 ms additional initialization. The source scan passed for 471 Lean files. The archive passed its manifest check after extraction. SHA-256 is `078043503934550bb323397ec4eb4933c0c256963b8efc0f0f048da6b58b2d68`.
- [x] Measure candidate 16 development badge startup on the harness-selected core. Process launch through the warm-up response took 18.355 s in one local run, 2.355 s above the 16 s limit. There is no agreed startup calibration. Recheck startup with the certified badge.
- [x] Measure the candidate 19 development overlay on the offline 40,492-byte proof. The development gate passed. F passed and both negative checks failed as expected. The three replays took 46.936, 45.518 and 45.717 ms. The median misses the local target by 0.962 ms before signature and parsing. Launch through warm-up took 17.164 s, 1.164 s over the local startup limit.
- [x] Diagnose candidate 15's clean-build rejection. Bundling Lvm6KS6 with PackedBundle0200 exposed K.FollowsQ to two modules using QK.FollowsQ. Preserve the Lvm6KS6 boundary and recheck PackedBundle0205, Lvm6PhBSp and five dependencies. All passed. Candidate 17 passed the source scan (471 Lean files, 31,028,768 bytes) and archive manifest check. SHA-256 is `8d4cccb382a8d4a6a3a0588438436ad89afc5143902a906e57d724e8974afe15`.
- [x] Stage candidate 18 with shared matrix products and shifted message windows. The updated products, direct evaluator and combined tables passed targeted Lean checks. The source scan passed for 473 Lean files (31,041,583 bytes). The extracted archive matched its manifest. SHA-256 is `ee2b70c11371ac5da39e06b0ba044c78e2693c1174784d66d0bb18d66cedd4da`.
- [x] Stage candidate 19 with aligned diagonals, selective page caching and shared factors. Removed unused legacy refinement proofs. The source scan passed for 474 Lean files (30,880,230 bytes) and the extracted files matched the manifest. Archive SHA-256 is `dd64e031153fea75fbc81b86de720d355375959ef0c2bc3c779b5a94a2c2fefd`.
- [x] Measure the first 15 timed requests using the sparse static binary. Step 14 produced 258,655 signed bytes. Step 15 took 141.096 s locally and produced 609,160 proof bytes, 613,952 signed bytes and an empty trace. Secure replay and certified acceptance are pending.
- [x] Correct candidate 18's clean-build failure in Lvm6VPhiChkG. When bundled, simplification already closed the zpassK_eq goal. Apply reflexivity only to remaining goals. Candidate 20 passed targeted Lean checks on the failed module and four dependents through Lvm6Inner4SpD8Sound. The source scan passed for 474 files. Archive SHA-256 after manifest verification is `933c2810930245a339e016790d373bcaed957d7d6fd1768cea67721edcc1f94e`.
- [x] Stage candidate 21 with independent node proof modules and startup optimizations. The source scan passed for 478 files (30,887,187 Lean bytes). The extracted files matched the manifest. Archive SHA-256 is `c93141786664269916b59a58376453f09d9bc026de2078b84608f3d3aa1bc987`. Measure startup on a compiled badge before drawing conclusions.
- [x] **Candidate 20 passed clean `rf-cert final`** with native assembly, kernel replay, gate, badge build and prover link. Lean build 1,166.1 s (956.202 projected), comparator 472.3 s (604.544 projected), gate 74.8 s (81.532 projected), badge build 99.7 s (122.631 projected). The kernel projection exceeds 600 s by 4.544 s. The Ubuntu-linked binary has 49,492,096 bytes and SHA-256 `f7bb1e306dd933d6aba3c8b9d5b166c9ef1376d0abfc3880fc3e4ef2d4f95a48`. A separate stream uses that exact executable. The first stream used the same nine assembly sources linked with Nix.
- [x] Stage candidate 24 with fixed-column runs, segmented lanes, checked rank-one sums, shared stream windows and endpoint tables. The five changed modules passed a combined development check. Source scan passed for 478 files (30,896,986 Lean bytes). Extracted archive matched the manifest. SHA-256 is `28521ba8a9e1f3dd0f9458af2904dc58d9e35d61536198697252ef3c16186e6f`.
- [x] [Audit the archive](packed674/unified/audit_package.py) against the clean candidate 20 run. Matched all 484 files to the manifest, the Lean sources and assembly hashes to the run, and the badge and linker binary to their recorded digests. The audit rejected the candidate 24 archive with the candidate 20 certificate and separately rejected the Nix relink as a substitute for the Ubuntu executable.
- [x] **Candidate 24 passed clean certification.** Its archive, verifier, assembly sources and Ubuntu-linked prover passed the release audit. The executable matches candidate 20 byte for byte. Local build 1,156.7 s (948.494 projected), comparator 474.3 s (607.104 projected), gate 74.8 s (81.532 projected), badge build 98.8 s (121.524 projected). The kernel projection is 7.104 s over the cap.
- [x] Measure one local candidate 24 badge startup through warm-up at 16.079 s. The separate intermediate check accepted the shortened stream's signed J for A and B, rejected F, and rejected the altered argument under both statements.
- [x] Stage candidate 25 with reweighted grid checks and one generic plan walker proof. All three band modules, their combination and the affected plan passed targeted Lean checks. Source scan passed for 478 files (30,851,984 Lean bytes). The extracted files matched the manifest. Archive SHA-256 is `87ed20469601544d4866163390ba68061656455d2aab063a9064412077bd47cc`.
- [x] Diagnose candidate 24's slow offline replay. The development driver using the clean gate object took 73.919 ms median on the 40,492-byte fixture. Generated C rebuilt the endpoint equality table on every read. Construct the table directly in the endpoint and verify the four calls occur in its constructor. The corrected bundled module passed Lean.
- [x] Stage candidate 28 with the endpoint fix, direct write counts and streamed plan construction. Source scan passed for 478 files (30,853,632 Lean bytes). The extracted files matched the manifest. Archive SHA-256 is `d10094ab656070837fd66c704084bd603eaecf12fc76695ce8d731a8743e75ee`.
- [x] Repair candidate 28's cold-build failure in PackedBundle0181. The fast pointer counter changed the reduction of singleton segment widths. Rewrote the builder proof with the established sum identity. The corrected file passed Lean and matched the staged candidate 29 source byte for byte. The source scan passed for 478 files (30,853,770 Lean bytes). Verified archive SHA-256 `38ae669802edf0ae8b962102cd53469d4afb5bf4dd8f67c058281776e6de2a0f`.
- [x] **Candidate 29 passed clean certification and the archive audit.** Local build 1,129.0 s (925.780 projected), kernel replay 453.4 s (580.352 projected), gate 77.6 s (84.584 projected), badge build 101.4 s (124.722 projected). The exact linked executable matches candidate 20. The badge SHA-256 is `b1071c618efa0cbb11e1002701d1b3784bc7a512433b74f7956e23c39401af70`.
- [x] Measure startup at 12.884 s through warm-up. The certified verifier accepted the shortened stream's J for A and B and rejected F and both changed arguments. A separate offline driver linked against the gate object accepted the 40,492-byte fixture and rejected A and the truncated trace. The three replays in one process took 71.608, 39.142 and 39.481 ms. That median excludes signature and parsing and does not establish the three-process time.
- [x] Replay 16 steps with the Nix static link of candidate 29's assembly. All 31 signatures replayed with byte-identical outputs and no refusals. The final proof has 40,711 bytes, 1,125 queries and a 180,895-byte signed file. The signed draw tickets reproduced every opening position and the 9,116 + 6,536 + 5,043 sibling bytes on top of 20,016 fixed bytes.
- [x] Record the portable dispatch timing failure. Timed and secure totals were 3,452.783 and 3,327.904 s (17.954 and 53.912 s projected). The slowest intermediate steps were 191.628 and 186.034 s (0.786 and 2.791 s projected). Final steps were 789.272 and 778.147 s (16.575 and **27.235 s** projected against 20 s each).
- [x] Add an explicit first-eligible staging mode with zero optional draws. Confirm the default produces byte-identical Rust source and only the three search budgets change in first mode.
- [x] Select 17/12/9 at unchanged domains for the first-eligible candidate. [Integer search](packed674/unified/sparse/ScheduleScreen.md) found a further 40.67-byte saving at 19% more expected trials with different domains. Removing another draw required at least 14.11 billion expected trials on the searched points. All seven affected Lean modules passed targeted checks, along with native transport and nonce layout tests.
- [x] Compute the [17/12/9 distribution](packed674/unified/sparse/nine_pmf.py) with 19,776 fixed bytes. First-eligible mean 40,435.84 bytes, median 40,441, p95 40,809, p99 40,905. Model probability below 40 KiB is 99.46%. Batched search work averages 819.70 million trials, with p99 2.677 billion. These are predictions pending accelerated measurements.
- [x] **Candidate 30 passed clean certification with native assembly.** Archive SHA-256 `5f5545e339c97d4d66ffa213f7658770f9639675be76d186fda3e3fa076e5295`. Verified all 488 files and the 49,488,472-byte executable. Local build 1,145.8 s (939.556 projected), kernel replay 446.0 s (570.880), gate 76.9 s (83.821), badge build 102.1 s (125.583). The first-eligible full stream uses the exact linked binary.
- [x] Screen [fixed search windows](packed674/unified/sparse/static_frontier.py) on a 10-million-trial grid. Expected sizes at 6, 7, 8 and 9 billion nominal trials are 39,778.19, 39,732.96, 39,694.23 and 39,660.54 bytes. These predictions include first-hit fallback when a window is empty. At 8 billion the allocation is 2.99/2.39/2.62 billion, with p99.9 total work of 8.750 billion. Six tests passed including an exhaustive comparison on small grids.
- [x] Verify the accelerated v2 terminal on a shortened 17/12/10 stream. Four files and seven signatures replayed exactly. The final request took 46.313 s timed and 46.043 s secure (29.385 and 31.383 s after subtracting measured search and opening). The signed trace reconstructed all 40,924 proof bytes and the first-eligible batch counts.
- [x] Expand the middle domain to 8,388,608 and the last to 3,145,728 positions. [17/11/9](packed674/unified/sparse/ElevenDomain.md) passed targeted Lean and transport tests. The fixed wire is 19,520 bytes. The first-eligible model predicts mean 40,134.21, median 40,151, p95 40,492 and p99 40,615 bytes. Independent simulation of 100,000 raw draws per policy reproduced those quantiles and a mean of 40,134.54 bytes.
- [x] Select [223 adaptive chunks](packed674/unified/sparse/adaptive.md) for candidate 31. At 7.483 billion nominal trials, predicted mean is 39,457.76 bytes versus 39,506.61 for fixed windows. [Simulation](packed674/unified/sparse/simulate_search.py) gave mean 39,457.37 (standard error 0.69), median 39,467, p95 39,810 and p99 39,993. The model predicts 8.893 billion trials at p99.9 including fallback. Adding 15 chunks saves 19.38 expected bytes and consumes about 28 more secure seconds locally at 55 ns per trial. Validate the selected tradeoff on the full stream.
- [x] Repair candidate 31 after the clean build rejected the old reader bound. Each position costs at most 8,661 + 7,675 × height + 1 steps, giving 3,665,326,768,128 across the expanded domains. Recompute the terminal extractor at 457,363 statements. The kernel checked the full 1,018,098-statement program with 30,478 statements to spare. The incremental build through `Solution` passed with unchanged declarations. The earlier failed package and the intermediate archive produced before the final count correction are superseded.
- [x] Retire the automatic certification queue. The secondary candidate 29 linked stream stopped after secure step 11 and candidate 30 stopped after timed step 10. Neither partial run counts as release evidence.
- [x] Correct the native middle-domain limit. The shortened run and isolated fixture both found that the packed sampler still used 2^22 positions. The terminal now compiles the original point and batch algorithms against its own layer heights. The boundary test passed. The [development fixture](packed674/unified/sparse/run.sh) reused the 450,199-byte signed J under its original key with a separate outer oracle. The 17/11/9 first-eligible proof measured 40,430 bytes, 1,126 queries and 63.03 s locally. The development gate passed. Its compiled verifier accepted F and rejected A and the truncated trace.
- [x] Check the 17/12/9 adaptive policy on a four-step development stream. All four outputs and seven signatures replayed exactly. The 39,566-byte proof cost 494.119 s timed and 441.643 s secure (10.376 and 15.458 s projected). Candidate 30’s certified badge accepted all three times and rejected both canaries and a changed opening. CPU 0 took 58.539, 74.219 and 45.438 ms. The projected median of 83.711 ms misses the cap.
- [x] Reuse the signed intermediate fixture with a separate development oracle for 17/11/9 adaptive search. It produced 39,468 bytes and 1,095 queries in 541.03 s offline. The compiled development replay accepted F and rejected A and the truncated trace. Its median was 41.575 ms in one process, excluding the outer signature check.
- [x] Evaluate [nested domain prefixes](packed674/unified/sparse/SharedDomains.md). Sharing would remove 2,883,584 of 4,980,736 bulk domain requests for 17/11/9, with no opening slots saved. `hidden_adaptive_tail` uses `HiddenCount.elsewhere` to replace one layer while holding other targets fixed. This fails when L0 equals L1. Keep independent domains. No correlated-domain implementation or performance measurements are claimed.
- [x] Compare [125 fold triples and alternative terminal degrees](packed674/unified/sparse/FoldScreen.md). Keep 4/4/4 with 128 low coefficients. The best domain-only refinement saved 2.91 expected bytes at a cost of 53% more mean trials. A hypothetical dense 96-coefficient terminal would require new proofs and projected 28.1 secure seconds at p99.9.
- [x] Reprice the [three tighter L0 list bounds](packed674/unified/sparse/ListBounds.md) from the master worktree. At 132,000 agreements and 65 bits, the first-eligible mean stays at 40,134.21 bytes while expected work drops by 150 million trials. At 223 adaptive chunks the mean falls from 39,457.76 to 39,359.62 bytes. Retain 17/11/9 because 16/11/9 requires 27.015 billion p99 trials. All seven chooser and PMF tests passed, including regeneration of the new stopping table.
- [x] Audit the original 17/11/9 four-step stream. All four outputs and seven signatures replayed byte-for-byte, with zero mismatches or refusals. The 39,349-byte proof contained paths of 8,992, 6,291 and 4,546 bytes and 1,091 queries. Final timed and secure steps were 634.485 and 451.733 s locally, projecting to 13.324 and 15.811 s. Both modes spent exactly 223 chunks.
- [x] Use measured search rates to compare [the tighter schedule’s runtime tails](packed674/unified/sparse/ListBounds.md#runtime-and-size-tradeoff). At 223 chunks the model projects 18.23 s secure at p99.9. The 100,000-draw simulation gave 39,359.32 mean bytes, 39,352 median, 39,691 p95 and 39,871 p99. The Lean marked-family bridge passed separately. Splitting the layer checks by band brought the estimated kernel replay increase to 11.5 local CPU seconds.
- [x] Verify the signed 39,349-byte proof in three fresh original development badge processes on CPU 0. Local times were 55.918, 41.970 and 42.649 ms, projecting to a 60.988 ms median. Both canaries and the changed opening were rejected. The [development checker](packed674/unified/check_development.py) audits replay first and refuses release streams. The certified checker still checks its badge hash.
- [x] Run first-eligible native 17/11/9 with the 132,000 bound against the same signed J and development outer key. It produced 40,399 bytes and 1,125 queries in 96.17 s. L0 dropped from 233,832,448 to 60,030,976 trials. The other layers rose to 583,270,400 and 372,244,480 trials on this instance.
- [x] Incrementally build the grouped lane contractions, folded opening evaluation and UInt64 parser through `Solution`. The development gate passed. On the identical signed 39,349-byte proof, the new badge took 38.434, 38.704 and 37.559 ms on CPU 0 (54.960 ms projected median), versus 42.649 ms median before. Both canaries and a changed opening were rejected. The unsigned fixture replay median was 37.893 ms.
- [x] Adopt the [faster 130,000 width proof](packed674/unified/sparse/rs130/README.md) for development. The kernel checked the 54-band grid in 4.161 CPU seconds versus 20.860 at 132,000 on the same cache, saving about 15.6 s including support code. The source scan, changed modules, and incremental build through `Solution` passed for 483 Lean files. The first-eligible proof and trace matched the 132,000 fixture byte for byte. All eight chooser and table tests passed.
- [x] Recompute 17/11/9 with ticket 267,698,353,477 and 223 chunks. The model predicts 39,335.47 mean bytes and 8.710 billion p99.9 trials. Simulation on 100,000 draws measured mean 39,337.06, median 39,343, p95 39,684 and p99 39,841. The first calibration projects 18.18 s secure at p99.9. These are development estimates.
- [x] Compare independent four-step runs with fresh service keys. The 132,000 proof was 39,094 bytes, with a CPU 0 median of 36.327 ms. The 130,000 proof was 39,625 bytes and 1,100 queries, with 37.396, 97.200 and 36.268 ms checks (53.476 ms projected median). Both streams replayed all four files and seven signatures exactly. Both badges rejected the two canaries and a changed opening. The samples are within their modeled p99 sizes.
- [x] Select **17/11/9, 130,000 agreements and 223 chunks** for release based on expected size, kernel cost and timing margin. The development gate passed and the compiled replay accepted F and rejected A and a short trace. The fresh final request took 499.498 s timed and 428.638 s secure, projecting to 10.489 and 15.002 s. Recalibration gives projected p99.9 of 12.097 and 17.263 s under fixed throughput.
- [x] Correct the release build after candidate 35 failed to create a thread in `PackedBandLayer0`. Group the 54 checks into three width ranges with identical data and conditions. The changed module and incremental `Solution` build passed. Isolated kernel replay took 5.96 user seconds. Verified all 493 files of candidate 36, including an exact match to the incremental sources and unchanged native assembly.
- [x] **Candidate 36 passed clean `rf-cert final`** with no provisional reasons. SHA-256 `fc4d4ee4e685e4f26711229874f56a3e84837b3c102b336373ad04cd735ebeaf`. The archive audit matched 483 Lean modules, nine native sources, the claim, badge and 49,495,432-byte linked prover. Local and projected seconds were build 1,048.4 / 859.688, kernel 421.4 / 539.392, gate 74.5 / 81.205 and badge 101.7 / 125.091.
- [x] Submitted `badaff68-5f73-435d-8269-eac807c2751b` to Yukon. [Validation PR #1043](https://github.com/Layr-Labs/recursion.fast/pull/1043) at `021ef804836d050019ed418369abe8f5ee8a2a3d` matches all 491 regenerated files. Candidate 37 drops the optional v4p engine and portable terminal to fit the 25 MiB upload cap. The v2 engine now requires PCLMULQDQ. All 483 Lean files are unchanged. The deterministic local archive SHA-256 is `36dc3371206a26fa01a66a25799a7b96bc8a0d6ce401793870cb119553506b9c`.
- [x] Complete [the full-bundle release checks](packed674/unified/Release1043.md). All 16 files and 31 signatures replayed exactly. The final proof was 39,901 bytes. CPU 0 measured 36.654 ms median (52.415 ms projected), CPU 19 measured 58.038 ms (82.995 ms projected). Both rejected both statement canaries and a changed opening. The official run uses the smaller seven-file assembly package.
- [x] [Diagnose #1043](packed674/unified/Release1043.md#official-result-and-correction). The exact seven-source package passed clean local and official certification. Yukon rejected timed step 16 after 30 signatures. The scalar four-worker terminal used an excessive nonce budget. The official service measured 19.076 million calls/s. Even mandatory search alone at 17/11/9 averages about 54 s at that rate.
- [x] Check the first-eligible 17/12/9 alternative through incremental `Solution`. The enlarged domains cut expected opening work to 101.7 million calls, but the p99 search alone uses 18.89 s. Test 18/12/9 with eight workers and vectorized Keccak to leave room for the rest of the final request.
- [x] Submit the [18/12/9 repair](packed674/unified/YUKON-fast18.md) as `fedfbb15-4615-473b-8afe-a3e9345b0121`. Incremental `Solution`, the development gate, source rule and both native links passed. The unsigned fixture replayed 1,159 queries on 41,764 bytes, accepted F and rejected A and a short trace. Median replay was 36.367 ms before parsing and signature checks. All 491 archived files matched the staged sources. The local archive SHA-256 is `2a3d6b347c63866aa4fe364e624f888ad75b43c0af1256559e5081c2036e89bc`.
- [x] Revive [17/11/9](packed674/unified/sparse/revive_l1/README.md) with 12,000 and 1,000 agreement bounds. The two grids, marked-family bridge and incremental `Solution` passed. A first-eligible unsigned fixture measured 40,211 bytes against a modeled mean of 40,134. The estimated p99 search alone is 18.95 s at #1043 service throughput. The smaller-domain 17/12/9 fallback models 40,881 bytes and similar search time.
- [x] [Record the official #1048 result and signed 17/11/9 test](packed674/unified/Release1048.md). Certification passed. Yukon finished timed step 16 in 15.189 s but timed out on secure step 16 before reporting L1 completion. The local 17/11/9 test measured 39,962 bytes, a 38.043 ms signed median and seven matched signatures, with 30.041 s for the secure final request. The smaller-domain 17/12/9 fallback passed incremental `Solution`.
- [x] Submit the [pipelined 17/11/9 revision](https://github.com/Layr-Labs/recursion.fast/pull/1053) as `e7be2f02-0edb-40c8-8dd1-b48920232de7`. All 491 PR files matched. [Shortened replay](packed674/unified/Release1048.md#pipelined-17119) matched four outputs and seven signatures. The proof measured 40,554 bytes with a 37.519 ms signed median. Secure work excluding opening search fell from 24.855 to 18.178 seconds locally. The [official release audit](packed674/unified/Release1053.md) matched the archive to the certified tree and confirmed ACCEPT.
- [x] **Minimize expected final proof size** across fresh oracle draws in two stages using the development workflow above.
  - [x] **First, optimize code parameters without optional Merkle grinding.** Accept the first nonce meeting each layer’s soundness threshold in deterministic order. Retain the required proof of work and account for its runtime. Use the Phase 4 PMF to rank configurations by expected total bytes, including fixed fields, opened rows and sibling hashes.
  - [x] Seek fewer opening queries by sweeping Reed–Solomon domain sizes and rates, BEEP folding schedules, degree bounds, terminal polynomial sizes and per-layer query counts. Derive and check the required ticket thresholds for each configuration. Also evaluate tree layouts, digest widths, sparse layouts and nonce packing.
  - [x] **Then reintroduce optional Merkle grinding** on the strongest feasible configurations. Preserve their first-eligible results as baselines. Compare nonce windows and deterministic stopping rules by incremental expected bytes saved, extra trials, timed prover cost and secure replay cost.
  - [x] Stop each stage when successive rounds show diminishing returns. Compare improvements in expected bytes with uncertainty and further search and validation costs. Report mean, median, p95 and p99 proof bytes, runtime tails and the proof-size versus prover-time Pareto frontier.
  - [x] Screen for the declared soundness, extraction and resource bounds, local verification below 44.755 ms, projected verification below 64 ms and all build, startup, timed and secure replay limits. Use [the agreed ratios](packed674/ratios.csv) for projections and check runtime headroom under grinding variance.
  - [x] Benchmark finalists on fresh inputs and keys, compare measured distributions with predictions, and select the configuration for final packaging.
- [x] Package the selected submission and run clean `rf-cert final` with native assembly. Verify the archive, comparator, kernel replay, gate, badge build and prover link.
- [x] Run the packaged executable through all 16 timed and secure steps. Verify byte-identical outputs, matching signature counts, three fresh badge runs, both statement canaries and altered-proof rejection.
- [x] Report limits and projected margins, then archive the reproducible package.

## Original plan

We need to correct the architecture of our unary compression experiment.

The current certified joint package at commit 4547f49 (documentation
3e65c2e) is a useful baseline, but it does not implement the desired
architecture. It concatenates two independently generated WHIR proofs,
shares their trace signature, and still verifies both component circuits
inside BEEP.

Preserve that implementation and its measured results on the existing
branch. Develop the following architecture on a new branch.

OBJECTIVE

Construct a genuinely unified intermediate WHIR argument followed by
a unary BEEP compression proof. The final BEEP circuit should verify
one intermediate argument, with one shared verification core, one
transcript, one signed trace and one opening protocol.

We are targeting the final-proof-size track.

The design must satisfy the actual Lean contract, full extraction
requirements, deterministic secure replay and all competition rules.

Do not modify the evaluator. Do not rely on unchecked assumptions,
signature unforgeability in the knowledge-soundness theorem, or any
special treatment by the benchmark runner.

1. REQUIRED ARCHITECTURE

Use the following statement names:

C = accumulated statement after step 14
D = leaf statement for step 15
A = nodeStmt C D
B = leaf statement for step 16
F = nodeStmt A B

The final required statement is F.

Steps 1–14:
    Keep the existing recursive prover and signed proof formats.

Step 15:
    Generate the normal signed proof for the fresh step-15 leaf D.

    Retain the signed step-14 accumulated proof pC and signed step-15
    leaf proof pD.

    Instead of compressing these into another ordinary recursive proof,
    produce an accepted witness-sending proof for A, encoding:

        Wit.node C D pC pD

    Prefer the existing witness-sending branch of our submission.
    Check that its dispatch, completeness, trace signing, extraction,
    size bounds and recursive acceptance all work for this input.

    The output must follow the actual signed-proof format.

    This is how we make the private witness of A legitimately available
    to the next request without hidden state or access to previous
    prover memory.

    Based on the existing measured signed proof formats:

        accumulated signed proof       258655 bytes
        leaf signed proof              350431 bytes
        encoded node witness           609160 bytes
        signed witness-sending file    613952 bytes

    These are estimates based on the observed proof shapes. Confirm
    with actual step-14 and step-15 outputs.

    The competition's pi_cap is 1048576 bytes.

    Verify that the incoming witness-sending representation is accepted
    under the final submission's actual verifier and key.

Step 16:
    Parse the step-15 representation and obtain:

        C, D, pC, pD

    Obtain the fresh raw leaf data xs from the runner.

    Construct a SINGLE new WHIR argument J for the conjunction of:

        A = nodeStmt C D
        acc vk C pC
        acc vk D pD

    AND

        B = leafStmt (dataRoot xs) xs.length
        xs.length = 2^17

    The intended intermediate witness is:

        W = (C, D, pC, pD, xs)

    plus whatever private auxiliary information is necessary to prove
    these statements.

    Do not generate a separate ordinary step-16 leaf proof if the
    unified argument can directly prove the fresh leaf relation.

    Do not independently construct another ordinary accumulated proof
    for A and then combine its serialized proof with a leaf proof.

    The computational work of proving the two underlying relations
    belongs in the intermediate WHIR prover.

    The final BEEP prover should only need to establish acceptance of
    the resulting unified intermediate proof for its two statements.

2. INTERMEDIATE PROOF INTERFACE

Introduce a distinct, unambiguous intermediate proof format and tag,
with an ordered pair of statements (A,B).

Implement a verifier conceptually equivalent to:

    VJoint vk c pi =
        parse pi as (A,B,argument)
        if c = A or c = B then
            verifyUnifiedWHIR vk A B argument
        else
            reject

The shared core must be literally the same oracle program for both
accepted statements.

The requested statement must only affect the membership check.
The ordered pair, verification key, protocol version, commitment,
domain parameters and all necessary public inputs must be bound
correctly into the intermediate transcript.

Ensure:

    VJoint vk A pi = VJoint vk B pi

as OProg programs, so the exact same ordered trace can be used in both
acceptance checks.

Use one genuine SIGN request for the intermediate proof's actual query
sequence.

The intermediate signed proof is:

    J = (piJ, traceJ, signatureJ)

The proof should have one unified commitment scheme and shared opening
schedule. Use one initial combined commitment where feasible.

The goal is one batched WHIR verifier. Merely wrapping two independent
WHIR verification calls in one function is not acceptable.

Do not assume one commitment necessarily implies a sufficiently cheap
verifier. Measure the complete verification circuit.

3. EXTRACTION ARCHITECTURE

This is the most important part.

There are two distinct extraction obligations.

A. FINAL BEEP EXTRACTION

Given an accepting final BEEP proof of F, recover enough private
information to reconstruct the complete signed intermediate proof J.

The final extractor must output:

    Wit.node A B J J

Prove:

    Rel (S.acc vk) F (.node A B J J)

Reuse and generalize the existing theorem:

    submissions/final/packed674/joint/Joint.lean
    Joint.single_replay

That theorem already establishes the generic validity of using one
signed proof twice when the verifier dispatches both statements to
the same core.

The final BEEP relation should establish:

    F = nodeStmt A B
    piJ.size < 2^64
    traceJ.length <= S.qV
    all trace queries are within queryCap
    SigOk vk (traceDigest traceJ) signatureJ = true
    (verifyUnifiedWHIR vk A B argument).runSeq traceJ = some true

The last condition must be checked once.

The final extractor must not need to execute the intermediate WHIR
extractor, recover the original raw leaf data, or reconstruct the
step-14 and step-15 signed proofs.

Its output consists of the two copies of the accepted intermediate
signed proof required by the node relation.

Count both copies against outCap and the actual machine fuel budget.

B. INTERMEDIATE WHIR EXTRACTION

The new intermediate verifier must have its own genuine knowledge
soundness proof against Rel (S.acc vk).

For an accepting intermediate argument under the actual random-oracle
log, establish recovery of a joint witness sufficient to produce:

    For statement A:
        Wit.node C D pC pD

    For statement B:
        Wit.leaf xs

Prove directly that the recovered witnesses satisfy the corresponding
relations under the final submission's own acceptance predicate.

The preferred design is a common decoded witness with two projection
functions.

The intermediate extractor can select the appropriate output using
the requested statement and the authenticated proof header.

Reuse the generic Joint.project_sound theorem if appropriate.

Handle A = B explicitly. A deterministic left-first selection is valid
when its recovered witness establishes the requested relation.

Do not assume that extracting an ordinary proof for A is equivalent to
extracting a witness for A. The latter requires the two accepted signed
children C and D.

Do not assume that a valid signed trace is a random-oracle log.

4. CRITICAL SOUNDNESS CONDITIONS

Read the binding contract before implementation:

    RecursionFast/Contract/Certificate.lean
    RecursionFast/Contract/Security.lean
    RecursionFast/Contract/Relation.lean
    RecursionFast/Contract/Extractor.lean
    RecursionFast/Contract/Oracle.lean
    RecursionFast/Contract/Signature.lean

The knowledge-soundness theorem must hold for every vk, including
an adversary that knows the signing key.

Distinguish carefully between:

    runSeq on an authenticated private trace
    runLog on the actual random-oracle query log

The outer proof is permitted to establish the contractual acceptance
of J using its signed trace and exact replay.

The intermediate argument's own knowledge-soundness proof must use
the actual random-oracle model.

Do not invoke the intermediate KS theorem on an arbitrary signed
private trace.

The final extractor only needs to establish contractual acceptance
of its two signed children. That is why the architecture can avoid
nested log extraction.

The intermediate verifier must independently satisfy KS when it is
invoked as a top-level verifier against a real random oracle.

The extractor receives only:

    c, pi, L

It does not receive vk separately.

Make sure any information needed from vk is recoverable from the
proof or the log and tied to the actual verified key.

Prove the new dispatch preserves the acceptance needed by all
existing witness-sending, recursive and terminal branches.

Do not simply assume previous branch soundness transfers to the
extended verifier.

5. DESIGN THE UNIFIED WHIR ARGUMENT

Investigate the most efficient way to batch the following relations
within one argument:

    - verification of the signed accumulated child C
    - verification of the signed leaf child D
    - direct proof of the new leaf computation B

Start by examining the existing inner-node and leaf protocols and
their corresponding typed and sponge relations.

Consider:

    - concatenated witness polynomial with disjoint regions
    - a shared commitment to all required witness columns
    - a tagged direct-sum constraint system
    - random linear batching of constraint claims
    - shared sumcheck reductions
    - a common WHIR opening and authenticated query schedule
    - reuse of shared Keccak and algebraic verification machinery
    - efficient extraction from a jointly committed witness
    - domain padding and alignment
    - reducing the number of independent matrix evaluations
    - minimizing the intermediate verifier's arithmetic circuit

The intermediate proof should be optimized primarily for the cost of
its verification inside BEEP, rather than its standalone byte size.

We have substantial projected prover-time headroom.

A larger intermediate proof is acceptable if it reduces the terminal
BEEP proof size and verification time, provided that all relevant
caps and extraction budgets hold.

Pay particular attention to trace size. Every additional oracle query
or transmitted authentication path can increase the signed trace
digest work inside BEEP.

Do not assume the previous WHIR knowledge bound transfers unchanged
to a larger combined domain.

Derive the new degree bounds, list bounds, query schedules, batching
error, commitment binding error and total knowledge error.

Use the existing knowledge-potential and certified WHIR machinery
where possible.

If one shared potential can establish extraction of both components,
prove it. Otherwise account explicitly for all additional error terms.

6. MACHINE EXTRACTOR

Implement the actual bounded extractor, not only a mathematical
existence theorem.

Investigate the reusable machinery in:

    JointSecurity.lean
    JointDispatch.lean
    JointXBranch.lean
    JointXReady.lean
    JointFinish.lean
    JointResources.lean
    JointWitness.lean
    JointPrivate.lean

The existing intermediate extractor selects between two serialized
ordinary proofs. That implementation cannot simply be reused for a
unified commitment.

Replace it with a decoder and projection scheme for the new joint
argument.

Establish:

    Computes S.ext S.E S.fuel

on the full contract domain, including malformed proofs, malformed
logs and inputs outside the benchmark's normal shape.

Check:

    error <= 2^-128 per query
    completeness_error <= 2^-40
    qV <= 2^16
    logCap = 2^120
    queryCap = 2^20 bytes
    outCap = 2^24 words
    progCap = 2^20 statements
    fuel(t) <= 2^48 + 2^16*t

Respect the actual declared claim.json values too, which may be
stricter than these season limits.

Count all decoder branches in program size, even if they are
mutually exclusive at runtime.

Prove output encoding, exact trace reconstruction, memory bounds,
word-address safety, data availability, fuel and decoder correctness.

Confirm that the two copies of J fit the outer extractor output and
that both possible intermediate witness projections fit.

Retain the existing general witness-sending completeness route where
appropriate, including all leaf sizes and arbitrary accepted node
witnesses.

7. FINAL BEEP CIRCUIT

Replace the existing joint terminal implementation that verifies two
ordinary proof components.

The new terminal circuit must verify one unified WHIR argument.

It should contain only:

    - public statement and ordered-pair binding
    - intermediate proof parsing
    - one exact intermediate verifier replay
    - one trace digest
    - one WOTS/Merkle signature verification
    - necessary consistency and resource checks

Avoid retaining the underlying leaf and recursive circuits inside
the final BEEP relation.

Do not retain a second independent WHIR verifier.

The final proof must preserve the required statement F. Do not
introduce a dummy leaf, an empty leaf, or an extra node.

The final signed BEEP proof must be distinct from the intermediate
multi-statement proof and must reject the runner's statement canaries.

8. PERFORMANCE TARGETS

Current certified joint baseline:

    Terminal proof            43641 bytes
    Local verifier median     68.669465 ms
    Projected verifier        98.20 ms
    Existing stack            21-bit
    Existing intermediate     225256 proof bytes
    Existing trace            2112 queries

Previous packed proof baseline:

    Terminal proof            43301 bytes
    Local verifier median     59.890 ms

Primary targets:

    Final proof               Minimize expected bytes until diminishing returns
    Local verification        < 44.755 ms
    Projected verification    < 64 ms
    Full clean certification
    All native limits satisfied
    Deterministic secure replay

Use the agreed calibration ratios from packed674/ratios.csv:

    Lean cold build           0.82
    Kernel replay             1.28
    Gate                      1.09
    Badge build               1.23
    Verifier                  1.43

    Total timed prover        0.0052
    Total secure replay       0.0162
    Intermediate timed        0.0041
    Intermediate secure       0.0150
    Final timed               0.0210
    Final secure              0.0350

Treat these as projections, not official results.

Try to fit the terminal circuit into a 20-bit stack if feasible,
but do not force this at the expense of correctness.

Measure the complete terminal cost, including:

    - intermediate verifier constraint count
    - typed matrix evaluation cost
    - Keccak permutation count
    - signature and trace authentication
    - physical stack words
    - intermediate opening schedule
    - terminal BEEP degree and domain sizes
    - final proof size
    - actual compiled verifier timing

9. DEVELOPMENT ORDER

Phase 1: Witness and extraction feasibility

    Implement and test the step-15 witness-sending representation.
    Prove the generic two-statement signed-proof extraction bridge.
    Specify the unified intermediate witness and its two projections.
    Establish the precise KS and machine-extractor obligations.
    Verify that no private-log or signature-trust assumption is needed.

Phase 2: Cost model and prototype

    Construct the unified intermediate argument layout.
    Estimate and prototype its verifier circuit.
    Determine whether it can meaningfully reduce final BEEP work.
    Compare with the existing joint and packed baselines.

    Do not spend hours certifying a layout that demonstrably cannot
    reach the required targets. Revise the design based on the data.

Phase 3: Unified WHIR implementation

    Implement the joint prover, verifier and shared opening.
    Implement the complete extractor.
    Prove the unified argument's security and resource bounds.
    Integrate it into the submission dispatch.

Phase 4: Unary BEEP compression

    Implement the single-core terminal verifier circuit.
    Implement the corresponding outer extractor and its proofs.
    Generate real terminal BEEP proofs.
    Optimize the domain sizes and opening schedule.

Phase 5: Release

    Build the actual submission package.
    Run a clean rf-cert final with the native assembly present.
    Confirm the Lean comparator, gate, badge build and prover link.
    Run the full 16-step timed and secure replay.
    Verify byte-identical outputs and matching signature counts.
    Check the certified badge in three fresh processes.
    Check both official statement canaries and altered-proof rejection.
    Report every measured limit and projected margin.
    Produce a reproducible submission archive.

10. IMPLEMENTATION DISCIPLINE

Keep all changes under submissions/final/.

Preserve the previous certified implementation and its measurements.

Use the repository's Nix development environment and respect the
shared machine resource constraints.

Do not weaken the rules, change the evaluator, use sorry, add axioms,
use unsound native shortcuts or assume unproven cryptographic
properties.

Do not call the new intermediate protocol Pure4. It is a new unified
argument and its design is not constrained to the existing ordinary
inner proof format.

Commit independently verified milestones.

Continue autonomously through implementation and certification.
If a proposed construction encounters a genuine mathematical obstacle,
identify the exact failed obligation, investigate alternative compliant
constructions and explain the consequences.

The definition of success is a fully certified, genuinely unary
compression package with a measured final proof and all performance
limits satisfied.

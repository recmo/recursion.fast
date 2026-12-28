# Final-proof-size improvements

Continue improving the final-proof-size submission on current master
(`7059e2f` or its latest successor).

Our starting point is the certified 14-column 15/12/9 candidate.
Preserve its shortened polynomial architecture (24832/1552/97),
compact witness placement, succinct MLE evaluation, adaptive RS
list bounds, nine-coefficient terminal recovery, tagged extractor
and optimal-stopping selector.

Investigate and incorporate the following improvements from competing
submissions. Work through them autonomously, maintaining a certified
baseline and committing independently verified improvements separately.

## Progress

See [measurements and reproduction steps](rs-guess/Grades14.md). Checked
items refer to the specific result named on each line.

- [x] Verify the archived baseline package, badge and fixture digests at `7059e2f`.
- [x] Measure baseline badge latency, startup and three mutation checks on two core types.
- [x] Sample compiled hotspots, compare #1183 and hoist the recovery padding allocation (`1fdec6a`).
- [x] Measure inclusive startup, signatures, replay, front, matrix, opening, recovery and projection stacks on the baseline.
- [x] Prove that the 64 cached lane products reproduce every routed page in ColumnProjection.
- [x] Prove word-level prefix reconstruction equals the extractor plan on all proofs and slots.
- [x] Re-run the complete certificate, comparator, kernel, Gate and both badge batches after the verifier changes (`e9a7e95`).
- [x] Attribute verifier phases and obtain slow-core headroom in the incremental driver ([measurements](rs-guess/internal/README.md#joint-lane-and-conjugate-contraction)).
- [x] Check shared-front layout, nonce sizes and replay spans with five halvings (`fcca05d`).
- [x] Check experimental shared capture, the compact public-matrix transformation and Rust-to-Lean front expansion.
- [x] Prove both shared sumcheck reductions through the compact five-halving grid specification in Lean.
- [x] Prove executable shared capture matches the compact grid specification and audit the component axioms.
- [x] Run the native shared prover against a signed intermediate and check the full unsigned trace and mutations in Lean.
- [x] Prove shared prefix machine reads and resource bounds, then check 2,020 words, 271 answers and nine coefficients.
- [x] Independently match shared path bytes and verify the 1,344-byte fixed saving on unsigned and signed outputs.
- [x] Reproduce the five-step shared stream with all nine signatures and check the signed reader, mutations and extractor prefix in Lean.
- [x] Prove shared scanner semantics, challenge copies, relocated tag reads and machine fuel and program bounds.
- [x] Prove terminal acceptance implies the tagged load on good logs and check guarded dispatch and query bounds for both formats.
- [x] Prove both shared histories and log-linked rows, including the scanner writes for all twelve challenge pairs.
- [x] Prove graded shared extractor execution across all layers and kernel-check the full 1,030,579-statement program.
- [x] Prove shared completeness and machine computation, conditional certification from recovered rows, and shifted assignment bounds.
- [x] Rebase draw charges and late root lookups, recheck the mask law and recover the shared front and first weight from history.
- [x] Prove full shared graded row recovery and SharedEntry.certified with the three standard axioms.
- [x] Package shared native AVX-512 and Lean sources, compare against the replayed terminal and check the package manifest and source rule.
- [x] Integrate shared gate and wire reductions, matrix transformation and full certificate.
- [x] Recompute whole-byte boundaries and retrain the selector for 15/12/9.
- [x] Match the complete serialized sibling stream against both signed traces and reprice identical paths.
- [x] Check the graded Lean build, comparator and default kernel replay.
- [x] Pass Gate and compile the graded badge with the original error and resource bounds (`d2e2932`).
- [x] Verify five-step signed replay, compiled acceptance, latency and nine negative cases on the graded candidate.
- [x] Check minimum widths and packed integer round trips for three bit schedules (`968df4a`).
- [x] Prove exact byte encoding, canonical decoding and projection of the retained high bits in `BitWire.lean`.
- [x] Implement the experimental Rust bit stream, test padding and evaluate rounded selector costs (`9e394ae`).
- [x] Authenticate a combined native shared and bit-packed fixture in Lean, prove padding checks and audit all serialized siblings.
- [x] **35.** Connect bit-level authentication to the Lean reader and extractor, certify and time the badge.
- [x] Correct digest-only P17 replay in the submission test and run all four tests against the archived source.
- [x] Vectorize the checkpoint position kernel and benchmark it against the baseline (`08376b9`).
- [x] Parallelize virtual Y, compare every lane at both layouts and measure 48 paired AVX2 kernel runs.
- [x] Add opt-in cooperative tree filling for both P17 stack layouts and check AVX2 and AVX-512 builds.
- [x] Defer the tree join behind a separate option and compare proof bytes and all oracle entries against the eager path.
- [x] Measure tree stealing and deferred joins on [paired Compact43 requests](rs-guess/Grades14.md#paired-full-p17-request-timings).
- [x] Rebuild Compact43 and compare positions and parallel virtual Y independently on [paired 16-step streams](rs-guess/Grades14.md#paired-compact43-final-requests).
- [x] Trace the [unified recursive call paths](rs-guess/Grades14.md#unified-recursive-call-paths) in three timed and secure requests and compare the local tree queue with the v4 assembly.
- [ ] Rebuild the unified recursive tiers and measure paired full-prover runs for each applicable native optimization. The [source audit](rs-guess/Grades14.md#recursive-cache-audit-for-task-41) found no matching `prove_inner4` source.
- [x] Match the [Yukon #1249 diagnostics](rs-guess/internal/Release1600.md#yukon-certificate-timeout) to the release tree and identify the kernel replay timeout.
- [x] [Reduce address table replay cost](rs-guess/internal/Release1600.md#local-address-table-replay-optimization), prove table equality, run the full local certificate and retest the archived signed fixture and mutations.
- [x] [Reuse extractor stage bounds](rs-guess/internal/Release1600.md#extractor-resource-proof-replay), compare paired kernel profiles, run the local certificate and verify unchanged binaries and signed fixture checks.
- [x] Reduce certificate replay time and pass the 600-second kernel limit on the target machine. [Yukon #1254](rs-guess/internal/Release1600.md#yukon-secure-step-timeout) passed in 523.8 s for release `70ee2c6`.
- [x] [Compare shorter terminal searches](rs-guess/internal/Release1600.md#shorter-optional-searches), build both CPU versions and verify the eight-window policy on a complete local signed stream with mutation tests.
- [x] Complete the 16-step target-machine checks before replacing the baseline. [Yukon #1262](rs-guess/internal/Release1600.md#accepted-12-window-release) accepted the 12-window release. The eight-window experiment has only local replay results.

## 1. Profile and fix verifier performance

Our latest packaged candidate passes the full Lean certificate but
exceeds the local 64 ms verifier limit. See the
[measurement report](rs-guess/Opening14.md#local-gate-and-compiled-verifier-15129).

Profile the actual compiled verifier, including startup, initialization,
signature verification, front verification, matrix evaluation, opening
verification, transcript reconstruction and coefficient recovery.

Identify and eliminate redundant computations, unnecessary allocations,
repeated decoding, expensive initializers and avoidable field operations.

Investigate the verifier implementation of
[#1183](https://github.com/Layr-Labs/recursion.fast/pull/1183).
They report a private verifier measurement of 44.46 ms on different
hardware. Determine which improvements transfer to our implementation.

Target comfortable headroom below the 64 ms verification limit and
16-second startup limit. Preserve the full security certificate and
measure the actual compiled badge.

## 2. Share arithmetic and Keccak sumchecks

Study [zkfriendly's submission #1183](https://github.com/Layr-Labs/recursion.fast/pull/1183).
Their construction combines arithmetic gate and wire sumchecks with
existing Keccak layers, saving 81 field elements and 48 nonce bytes,
for a total reduction of 1,344 fixed bytes.

Investigate adapting their construction to our compact 14-column front.

- Share the 15 weighted cubic and five ordinary quartic rounds of
  the gate reduction with existing Keccak rounds.
- Share the 15 weighted quadratic and six ordinary cubic rounds of
  the wire reduction with existing Keccak rounds.
- Apply the necessary coordinate transformation to the public matrix
  while preserving the witness evaluation point.
- Preserve our existing compact witness placement, shortened polynomial
  projection and five Frobenius halvings wherever compatible.
- Optimize the resulting nonce encoding and transcript schedule.
- Update the verifier, prover, extractor replay, machine program,
  proof encoding, query accounting and soundness proofs together.

Study their `SharedCodec`, `SharedSpec`, `SharedBlock`, `SharedGate`, `SharedWire`
and associated grid, matrix and native integration modules.

Determine the exact achievable saving against our existing 5,800-byte
front. Aim for 936–1,344 bytes of additional fixed savings.

Prefer integrating the construction into our maintained source code
over patching generated assembly.

## 3. Optimize whole-byte Merkle label schedules

Our current 15/12/9 candidate retains conservative 29/30/31-byte
Merkle label boundaries despite already supporting adaptive mean
charging.

Recompute the optimal whole-byte schedule using the actual candidate
parameters and certified integer inequalities.

Use these starting candidates, expressed as cumulative remaining-depth
boundaries for 29-byte and 30-byte labels.

| Layer | Current | Candidate |
|---|---|---|
| L0 | 3 / 6 | 7 / 14 |
| L1 | 0 / 3 | 4 / 11 |
| L2 | 0 / 2 | 1 / 8 |

Retain the existing 1841/54 bank and retroactive charging split
initially.

Update all relevant Lean definitions, generated certificates, native
serialization, Merkle authentication, extractor logic and selector
cost calculations.

The projected first-ticket saving is approximately 381 bytes with
no additional commitment or nonce-search work.

Verify the projection independently and rerun the complete certificate.

## 4. Implement bit-granular Merkle labels

Study [GumbiiDigital's submission #1161](https://github.com/Layr-Labs/recursion.fast/pull/1161).
They replace whole-byte Merkle grades with individually certified
bit widths at each tree depth.

Generalize this approach to our 15/12/9 layout.

- Determine the minimum admissible bit width at each depth from the
  actual mean-charging and retroactive collision inequalities.
- Implement a deterministic bit-packed authentication stream.
- Prove codec correctness, canonical decoding, authentication,
  extractor compatibility and soundness in Lean.
- Update the native prover and exact multiproof cost model.
- Retrain the optimal-stopping selector using actual serialized costs,
  including bitstream rounding and shared siblings.
- Measure the additional compiled verifier overhead.

Evaluate at least these accounting strategies.

- Existing 1841/54 split, projected saving of approximately 543 bytes.
- Their 1583/312 split, projected saving of approximately 570 bytes.
- An independently optimized split for our actual parameters.

Measure both projections against the original conservative schedule.
The estimates already include the whole-byte savings from step 3.

Prefer the simpler accounting if the incremental benefit of changing
the split is insufficient.

## 5. Optimize native prover performance

Study the prover-only improvements in
[#1180](https://github.com/Layr-Labs/recursion.fast/pull/1180) and
[#1184](https://github.com/Layr-Labs/recursion.fast/pull/1184).

Investigate the following changes.

- Cooperative `TreeFill` work stealing.
- Deferring tree computation barriers until their outputs are needed.
- Parallel `virtual_y` construction in the sponge prover.
- Eight-wide `F128x8` vectorization of `PositionTables.mask_a`, `round`
  and `bind`.
- Accumulation of unreduced carryless products before field reduction.
- Overlapping memory initialization with signature requests.
- Reducing synchronization, memory traffic and worker idle time.

Check which optimizations are already present in our actual compiled
prover and which transfer to our architecture.

Benchmark each independently using paired, alternating-order runs
with identical fixtures and oracle keys.

Use AVX-512 on supported hardware and AVX2 as the development fallback.
Do not use portable implementations for performance comparisons.

## 6. Investigate recursive verification of the private accumulator

The 44 coordinates and claimed evaluation occupy 720 header bytes.
This is the maximum gross saving before any added proof costs.

- [x] Move the accumulator into the private witness in a prototype. Bind it
      to the preceding recursive computation and prove `Φ_both(a) = y`.
- [x] Compare direct verification in the terminal circuit, sharing the
      existing sumchecks, and discharging the claim at the penultimate step.
- [x] Evaluate reconstructing just the 16-byte claimed value from the public
      point as a smaller independent change.
- [x] **46.** Use cached, incremental builds to measure added constraints,
      witness occupancy, net serialized bytes, proving time and verifier
      latency. Check extractor compatibility and the Lean soundness
      proofs. Decide whether to include the private accumulator before
      requesting confirmation for final validation.

**Task 46 development decision.** Include the [single-digest terminal proof](rs-guess/internal/README.md)
in final validation. It checks the entire accumulator and both child
digests internally and saves 688 fixed bytes. The 974 added multiplication
rows use 5,844 sparse terms. The witness occupies 247,845 of 249,856
words. The extractor fits in 1,027,085 statements. The incremental
CertificateR check passed with only standard Lean axioms, including
the proof for oversized logs and the bit-packed root lookup.

The 1600/295 five-step fixture used 36,103 proof bytes. The final
request took 25.398 seconds locally and 29.558 seconds in secure replay.
The recursive prefix used the fallback implementation. These functional
timings cannot establish accelerated prover performance.

The [compiled development driver](rs-guess/internal/README.md#local-single-digest-verifier-measurements)
passed all six signed checks and both nine-case rejection batches.
Lean proved its signed check equal to the private submission's check.
Local median verification took 105.659 ms on CPU 4 and 150.040 ms on
CPU 19. Both exceed 64 ms. Private projection accounted for 43.2% of
CPU 19 samples. After the joint lane and conjugate optimizations,
the signed incremental driver at `b1101db` took 56.834 ms median on CPU 19.
The hot modules used the harness compiler flags. Startup through warm-up
peaked at 13.59 seconds. The [clean certificate and Gate badge](rs-guess/internal/README.md#clean-single-digest-certificate-and-compiled-badge)
at `170c24e` passed the certificate checks and all nine rejection tests.
Startup stayed under 16 seconds. CPU 19 exceeded 64 ms in the first
signed batch. Keep the baseline until the target-machine run passes.

- [x] Build and certify the [single-digest release archive](rs-guess/internal/Release1600.md)
  at `c3c5ea2`. Verify the local AVX2 replay across 16 steps, all 31
  signatures, the checkpoint, the 36,123-byte proof and mutation tests.
  The subsequent 12-window AVX-512 release passed task 42 in #1262.

## Execution and acceptance criteria

- Follow the repository's `AGENTS.md` and use its Nix development shell.
- Inspect current master and existing worktrees before starting.
- Preserve the existing certified 15/12/9 candidate as a reproducible
  baseline.
- Avoid duplicating work already incorporated into master.
- Keep all submission changes within `submissions/final/`.
- Do not modify the evaluator, contract or benchmark rules.
- Preserve the full 128-bit knowledge soundness guarantee at logCap
  2^120, with no additional assumptions.
- No `sorry`, `admit`, untrusted axioms or bypasses of certificate checks.
- Verify extractor program size, fuel bounds, query limits and all
  probability accounting.
- Run targeted Lean checks during development and full certificate,
  comparator, kernel replay, Gate and badge checks before cutover.
- Verify deterministic timed and secure replay, including signatures.
- Check malformed-proof rejection and mutation tests.
- Measure verifier startup and verification latency.
- Retrain and evaluate selection policies after proof-format changes.
- Separate analytic projections, simulated holdouts, local benchmarks
  and official results in reporting.
- Commit each independently verified improvement separately.
- Keep the certified baseline available until its replacement passes
  all necessary checks.
- Proceed through the full list without waiting for confirmation
  between stages unless genuinely blocked.

## Objectives

At master commit `7059e2f`, the expected proof size is approximately
38,437 bytes. The local signed fixture measured 38,454 bytes. The full
Lean certificate passes. Compiled verifier performance still needs
improvement.

| Competition entry | Proof size | Prover time |
|---|---:|---:|
| [#1161](https://github.com/Layr-Labs/recursion.fast/pull/1161) | 39,160 bytes | 30.190 s |
| [#1183](https://github.com/Layr-Labs/recursion.fast/pull/1183) | 37,844 bytes | 30.113 s |

Aim for the following results.

- Below 37,000 bytes.
- Stretch target of 36,500 bytes.
- Below 29 seconds total proving time.
- Comfortable verifier and secure replay headroom.
- Improve the Pareto frontier for both proof size and product score.

Treat these as optimization objectives. Validate each projected saving
against the implemented and certified result.

## 7. Switch to the optimized Merkle accounting split

- [x] **47.** Before requesting final validation, switch the bit-packed
      candidate from 1841/54 to 1600/295. Update the native prover, Lean
      reader, extractor and soundness accounting together. Retrain the
      selector using rounded multiproof costs. Use cached, incremental
      checks to verify the 128-bit error bound at `logCap = 2^120`, test
      signed replay and measure the savings against 1841/54 on identical
      paths and simulated holdouts.

The [1600/295 development candidate](rs-guess/internal/README.md#1600295-signed-replay)
passed all 138 affected Lean modules and signed five-step replay.
On the same paths it saved 30 bytes on the first fixture and 28 on
the second. Two 50,000-sample holdouts averaged 35,828.76 bytes
after selection, a simulated saving of 26.49 bytes. The local signed
fixture measured 36,103 proof bytes. The packaged baseline is unchanged.

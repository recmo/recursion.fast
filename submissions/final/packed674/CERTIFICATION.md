# Certification work on the packed terminal

## Current 41-opening release

See the [release notes](YUKON.md) for the #939 CRT port on #946, domain sizes, build instructions and certification results. The fixed portion is 21,752 bytes. The historical measurements and configurations below predate this change.

[PackedCertified.lean](PackedCertified.lean) proves `Packed674.Machine.packedCertificate` for `candidate packedProgram` and the #674 declaration at logCap 2^120. The targeted Lean check reported only `propext`, `Classical.choice` and `Quot.sound`. The [entry builder](stage.py) renders the challenge and uses the theorem to prove `RecursionFast.Challenge.certified` for that submission. Kernel replay of the assembled entry and the native benchmark are separate checks.

## How the proof closes

1. [PackedJointChargeLaw.lean](PackedJointChargeLaw.lean) bounds the combined per-query drift. The dispatcher excludes the 69-byte and 261-byte Merkle requests from transcript tests. Those requests can spend the budget on commitment binding. [PackedRetroLaw.lean](PackedRetroLaw.lean) bounds short-label hits against all previously paid draws. The count includes draws whose continuation digits have yet to arrive.
2. [PackedOpeningLaw.lean](PackedOpeningLaw.lean) instantiates the opening argument for all three trees. The row table freezes when the root appears. The exception set freezes just before the draw. [PackedRaggedLate.lean](PackedRaggedLate.lean) reduces a later opening outside those exceptions to a match with the canonical label from the earlier table. [PackedAdmit.lean](PackedAdmit.lean) places that match in the charged event.
3. [PackedJointExtractPlan.lean](PackedJointExtractPlan.lean) recovers the packet and chooses one completion for all scheduled plans and visibility bounds. [PackedHiddenPlans.lean](PackedHiddenPlans.lean) accounts for hidden coordinates with a total allowance of 3/2^528. The verifier checks the high coefficients needed by this argument in [PackedHighGuard.lean](overlay/PackedHighGuard.lean).
4. [PackedBEEPCascade.lean](PackedBEEPCascade.lean) links the three four-fold stages. [PackedPaidStack.lean](PackedPaidStack.lean) identifies the stack and [PackedBEEPGridGood.lean](PackedBEEPGridGood.lean) establishes the eligibility condition. [PackedJointExtractCore.lean](PackedJointExtractCore.lean) uses the same witness for the node relation and machine output. [PackedJointExtract.lean](PackedJointExtract.lean) combines extraction, completeness, query limits and machine bounds.

## What Lean checks for the packed candidate

[PackedMaskCert.lean](PackedMaskCert.lean) proves the conditional theorem `certificate_of_masks`. It fixes the machine code for the log index, domain scans, row probes, selection, restoration, path reads and decoding. The closed proof supplies the setup, finish, scheduling, recovery and resource bounds.

[PackedJointPlan.lean](PackedJointPlan.lean) first gives the single-plan result. [PackedMultiplicity.lean](PackedMultiplicity.lean) and [PackedMaskPrice.lean](PackedMaskPrice.lean) then use #901’s two repeat thresholds to pay for several choices at a repeated coordinate. The limit is one plan for a table with no repeated coordinate, two with at most one repeat per layer and 32,768 otherwise. The proof uses the mean over completions of the domain table consistent with the log. It charges an initial average of at most 1,895 + 1/16 units of 2^-139. [PackedVariable.lean](PackedVariable.lean) proves the adaptive bound for a conditional rate whose average is unchanged when a new answer arrives.

[PackedMaskKS.lean](PackedMaskKS.lean) combines this rate with 152 units for the shared full-digest event and half a unit for load events. The legacy load events take at most a quarter unit. [PackedLateBad.lean](PackedLateBad.lean) bounds the packed overload event by 2^-150 and [PackedOpeningLaw.lean](PackedOpeningLaw.lean) handles the zero-query case separately. [PackedMaskJoint.lean](PackedMaskJoint.lean) obtains one table simultaneously satisfying the list and repeat conditions and all scheduled tests. [PackedSchedule.lean](PackedSchedule.lean) selects tests using only the prefix and current request. It requires the caller to identify the right event at each request.

* [PackedMachine.lean](PackedMachine.lean) dispatches on the succinct and terminal flags. The terminal has to handle every permitted tape, including short proofs. The wrapper removes #674’s WHIR size gate and proves Computes given the terminal resource proof. A terminal of at most 793,000 IR statements fits alongside the original inner decoder.
* [PackedInner.lean](PackedInner.lean) proves extraction for the three inner modes against the packed parent relation, including child acceptance, in-domain XIR execution and out-of-domain search.
* [PackedPaths.lean](PackedPaths.lean) and [PackedOpenings.lean](PackedOpenings.lean) prove that a successful row loop has a logged domain point and a linked leaf for every draw, preserving order and repetitions. The actual verifier now calls that loop. The 46,092-byte native development fixture replayed through dispatch with the same 1,230 queries. The path result alone gives no uniqueness guarantee for truncated labels.
* [PackedPotential.lean](PackedPotential.lean) combines the inner potential, a terminal potential and the shared collision charge. It also accounts for BadOff. The terminal may spend 1,895 units on a query that cannot introduce an inner node, and must have nonpositive drift on other queries. The domain, leaf and parent requests meet the first condition by length. [PackedChain.lean](PackedChain.lean) extends this separation proof to the packed header and all subsequent requests prefixed by a prior chain answer. The proof uses the checked version byte, uniqueness of full answers and the inner parent relation. It covers the actual advance, draw and expansion operations.
* [PackedRisk.lean](PackedRisk.lean) defines the conditional probability of a marked or highly repetitive domain table. Its average is unchanged under a fresh request, including an adaptively chosen request. [PackedDrift.lean](PackedDrift.lean) charges this probability once at the first request. [PackedCompletion.lean](PackedCompletion.lean) proves that when this risk is below one, there is a single completion for all three layers with neither bad event that agrees with every successful verifier point lookup.

* [PackedIntegration.lean](PackedIntegration.lean) connects a successful authentication call to the sampled positions, the scanned coordinates and unique opened rows under a no-clash premise. The dispatch checks the embedded verification key before accepting the terminal branch. The native fixture used toy child signatures and the interpreter ran the verifier against its trace. This does not test signed acceptance.
* [PackedPipeline.lean](PackedPipeline.lean) runs the three layers in reverse order. Each layer scans the domain, loads rows and runs 32 limb solves. [PackedCoefficients.lean](PackedCoefficients.lean) proves coefficient recovery from distinct coordinates and little-endian rows with at most four disagreeing rows. The selector and log reader establish these hypotheses given an eligible set and a valid four-fold reduction.
* [PackedIndex.lean](PackedIndex.lean) builds the sorted log index once during layer 2. [PackedTapeKeys.lean](PackedTapeKeys.lean) handles 69-byte internal requests and 261-byte leaf requests at both leaf depths. [PackedSearch.lean](PackedSearch.lean) proves the binary search finds the earliest matching key before the cutoff. With unique log queries and no earlier competing query for that key it finds the exact entry. Competing queries include malformed encodings. [PackedHeapAddress.lean](PackedHeapAddress.lean) computes the five-byte header from a heap position. [PackedSeek.lean](PackedSeek.lean) checks their composition, including the register frame and resource counts.
* [PackedList.lean](PackedList.lean) gives one completion consistent with all visible domain answers when the conditional risk is below one. For each layer and every received word, any finite list of 16-lane polynomial tuples matching at least the table threshold plus 15 positions has at most the stated cardinality. The extra 15 allow discarding repeated field points.
* [PackedSelection.lean](PackedSelection.lean) proves that a scan fills the quota with distinct coordinates, given a correct eligibility test and enough visible positions. [PackedRestore.lean](PackedRestore.lean) reloads the four root words and the cutoff from a five-word header per layer. Its `select_batch` theorem checks the handoff to the reader for a staged header and rows that the machine can read.
* [PackedWalk.lean](PackedWalk.lean) follows the sorted tape index using the physical path at either leaf depth. [PackedRoute.lean](PackedRoute.lean) selects the branch from a logical position. [PackedGather.lean](PackedGather.lean) copies 32 little-endian words per selected row and connects them to the coefficient solver. [PackedLift.lean](PackedLift.lean) uses the reverse-fold invariant to obtain the four-row error bound. This requires a good final polynomial matching the folded samples.
* [PackedFoldRow.lean](PackedFoldRow.lean) proves that the executable array fold uses the same least-significant-bit-first lane order as the mathematical fold. It also checks the target and sample updates. [PackedJudge.lean](PackedJudge.lean) relates the 16-lane machine implementation and Horner evaluation to the same field equation.
* [PackedRawFetch.lean](PackedRawFetch.lean), [PackedRawWalk.lean](PackedRawWalk.lean) and [PackedRawPath.lean](PackedRawPath.lean) prove that a path either fails or supplies a definite 256-byte row. They account for malformed requests that match the sorted index. The resulting `prefixRow` depends only on the log before the cutoff, the root and the position. [PackedCoverage.lean](PackedCoverage.lean) proves probe coverage from the staged reader and scanned coordinates. A clear path opened before the cutoff yields exactly the authenticated bytes.
* [PackedScanLive.lean](PackedScanLive.lean) relates all three scans to one domain completion. The scan proof needs clear presence flags on entry and preservation of the scanned points during setup. It permits arbitrary old data in the other four words of each slot.
* [PackedCharts.lean](PackedCharts.lean) covers every distinct-coordinate selection using at most 2^15 choices of rows per layer. Two positions with the same coordinate can have different row bytes. The selector can use either one. [PackedChartList.lean](PackedChartList.lean) transfers the marked-family bound to every received word on this domain for arities up to six.
* [PackedProbeRun.lean](PackedProbeRun.lean) proves `probe_ok` given `Coverage` and the staged challenges and polynomial. [PackedLayerRun.lean](PackedLayerRun.lean) connects this probe to all 32 extracted coefficient columns. The reduction must exclude the pulled bad predicate for the possible choices of representatives.

* [PackedGroup.lean](PackedGroup.lean) counts digest answers passing both the fee check and a specified bad field set. [PackedPairCharge.lean](PackedPairCharge.lean) bounds a two-field bad set with at most price × 2^128 pairs. [PackedCredit.lean](PackedCredit.lean) reserves the conditional cost of the second answer after the first. These bounds require a proof of the cardinality premise for each protocol stage.
* [PackedLedger.lean](PackedLedger.lean) proves `Accounted.law`. It sums pending charges, including charges for the same query, and converts a per-query transition bound into the drift bound used by the joint potential. [PackedAccepted.lean](PackedAccepted.lean) ties live logs to the checked header, the initial seed call and a common domain completion. The joint argument supplies coverage for failing transcripts.
* [PackedSeed.lean](PackedSeed.lean) identifies the unique seed query and checks its ticket against the layer price. [PackedFreeze.lean](PackedFreeze.lean) uses the full-digest window rule to place root preimages before this query. It recovers an opened row from that prefix provided no edge on its path acquired a late preimage. This leaves the probability of such edges and earlier competing short labels to bound.

* [PackedDrive.lean](PackedDrive.lean) checks that the actual front schedule consists of reads and draws, preserves the chain, and reaches the opening with the same claim and dot product. [PackedSeedRun.lean](PackedSeedRun.lean) proves that each seed call consumes 136 bytes and leaves 96 pending. [PackedEntry.lean](PackedEntry.lean) identifies the first mixing challenge, whose three answers and nonce occupy bytes 6,360 through 6,415 counting from zero.
* [PackedStages.lean](PackedStages.lean) and [PackedStep.lean](PackedStep.lean) invert the verifier loop into its two transitions and terminal check, including the 132 terminal coefficients. [PackedRounds.lean](PackedRounds.lean) proves each four-fold call consumes 816 bytes and identifies both logged digests for every challenge pair at the actual price. [PackedAuthRun.lean](PackedAuthRun.lean) follows the draw and row requests, including the final cursor position relative to the opening start.
* [PackedTrace.lean](PackedTrace.lean) and [PackedThree.lean](PackedThree.lean) combine these facts for a live accepted transcript. `LiveTranscript.three` provides the three frozen roots, all twelve challenge pairs, draw lists of the required lengths and opening evidence, with the exact concatenated alpha array and low 128 coefficients for the final equation. It does not show that the machine has reconstructed the samples or recovered a witness.

* [PackedRootEntry.lean](PackedRootEntry.lean) places the root query strictly before the seed for every checked layer. The full digest makes the root entry unique. [PackedRootSearch.lean](PackedRootSearch.lean) finds it with the sorted index and adds 14 words, the size of the 69-byte request with length and digest. [PackedCutoff.lean](PackedCutoff.lean) stores that position in the header and proves the reader can use it. [PackedExtLayout.lean](PackedExtLayout.lean) fixes root offsets 6224, 7296 and 13704 and high-coefficient offsets 7232, 13640 and 18256. [PackedExtStaged.lean](PackedExtStaged.lean) reads these words, initializes the reader, finds the root and saves its cutoff, given an initial search limit beyond that root. Using this earlier cutoff also requires bounding late child preimages relative to the root entry.
* [PackedBook.lean](PackedBook.lean) implements a ledger for any policy whose action is priced before the answer. It pays all pending charges for the current request and retains the rest. [PackedPayment.lean](PackedPayment.lean) proves that a live log avoids each charged field event and each paid pair whose second query occurs later. [PackedOrdered.lean](PackedOrdered.lean) proves the required order for actual logged pairs by the full-digest window rule. The policy must identify the right event without knowing the response, even for prefixes shared by multiple possible transcripts.

* [PackedFuture.lean](PackedFuture.lean) and [PackedFutureRun.lean](PackedFutureRun.lean) extend this argument to finite trees of requests. Each tree reserves the conditional mean of its next step. A query advances every matching tree, including overlapping tests. [PackedDrawRun.lean](PackedDrawRun.lean) proves that a test for a draw follows the actual digest sequence in a clean log even with unrelated intervening requests.
* [PackedBucket.lean](PackedBucket.lean) and [PackedDrawHead.lean](PackedDrawHead.lean) count 40-bit multiply-high draws. The first digest contributes four digits from bytes 0–15 and 24–27, a separately checked fee word at bytes 16–23 and four unused bytes. Later digests supply up to six digits each. [PackedDrawPrice.lean](PackedDrawPrice.lean) proves that the fee passes and every sampled position lies in a fixed set with probability at most 2^-130 for sets of at most 143,991, 14,349 and 1,130 positions respectively.
* [PackedVector.lean](PackedVector.lean) and [PackedFieldPrice.lean](PackedFieldPrice.lean) give the probability and exclusion rules for arbitrary field-vector lengths. Only the first digest pays a fee. The continuation consumes fresh digest queries and yields one extension-field element per answer.
* [PackedChartAgreement.lean](PackedChartAgreement.lean) proves that each choice of representatives retains at least agreement + 6 folded matches from agreement + 21 positions. [PackedSites.lean](PackedSites.lean) defines the tested positions from the prefix, coordinates, challenges and target polynomial. [PackedRecoverSites.lean](PackedRecoverSites.lean) reduces missing rows in this set to absent coordinate queries.
* [PackedDrawQuota.lean](PackedDrawQuota.lean) and [PackedDrawn.lean](PackedDrawn.lean) connect that test to the machine. If the plan selects the test at the actual query and a set plus the allowed exceptions covers all sampled positions, the set has at least agreement + 21 positions. This gives the selector quota even after 15 repeats and the allowed misses.

[PackedOpenTree.lean](PackedOpenTree.lean) localizes ambiguity to the paths of drawn positions. This is necessary because charging up to 2^120 prior labels against every 29-byte answer would cost 2^-112 per query.

## Certified local release

`stage.py --release` produced archive SHA-256 `ab6f40007802b92f3ac05b7a7183bc412e27d3523c3a767d26324412b10785af` twice, byte for byte. It contains 456 Lean files (29,902,291 bytes), eight assembly files (134,091,064 bytes) and the 160-byte claim. The release includes the optimizations below and enables `--prune`. This removes unused legacy lemmas and groups the packed band checks by layer. The assembly and claim match the [16-step run](integrated/README.md).

The unmodified local Nix `rf-cert final` harness returned `ok` with no provisional reasons and linked a 33,203,248-byte prover. The source rule found zero issues. The cold run used six physical performance cores on an i5-14500, with the local Lake wrapper's two threads. An earlier run using mixed cores timed out at 1,200 seconds with ten modules remaining.

| Local phase | Seconds | Season cap in seconds |
| --- | ---: | ---: |
| Cold Lean build | 1,135.1 | 1,200 |
| Comparator including exports and kernel replay | **346.4** | 600 |
| Gate | 71.6 | 120 |
| Badge build | 87.2 | 180 |

The comparator finished 103.6 seconds below the 450-second target. The gate passed with 86,579 constants in the theorem closure and only `propext`, `Classical.choice` and `Quot.sound`. The gate log also contains 22 duplicate normalized declaration name diagnostics during compilation. The badge SHA-256 was `11870b610810f0ef23eebe4b556565c6ef07809da08b298b49d2ec6c0548530f`.

Three fresh processes pinned to a single core accepted the 45,226-byte proof after the organizer warm-up in 64.905, 60.634 and 58.118 ms. The 60.634 ms median clears the 64 ms cap with little margin. This is a local certificate and verification result. The portable four-core timed stream took 5,077.512 seconds with extended timeouts. Every step exceeded 20 seconds. The Zen 4 prover time and frontier position remain unmeasured.

## Earlier unpruned release with 456 Lean modules

The earlier candidate combined `--candidate --fast-kernel --light-imports --cluster --cache-inverses --fast-stream --trim-legacy`. Two independent staging runs produced the same 465 files and the same compressed archive. The archive SHA-256 is `c2bcd3ef761794000475f2b41e77a894d694a30cc10b62eaeb5c3a0fed8fb171`. It includes 31,237,124 bytes of Lean, eight assembly files (134,091,064 bytes) and the 160-byte claim. The claim and assembly are identical to the earlier 16-step test.

* [Module grouping](cluster.py) combines small files with related imports. The assembler keeps private declarations separate and [qualifies names](cluster-patches) when inherited namespaces overlap.
* The [lighter dependencies](light) use the basic rational-function maps for the affine chart and an elementary Bernoulli bound for the commitment tail. The packed proof explicitly imports the logarithm results it needs.
* The verifier [caches the inverse roots](inverses) and [shares partial sums for 17-term circular dot products](speed). The proof relates the resulting streams to the original specification. The 128 rows of one round use 384 prepared products plus 136 full products for the inner sums, compared with 2,176 prepared products previously.

| Local measurement | Result |
| --- | ---: |
| Lean modules in checked import closure | 456 |
| Challenge and solution export | 2.440 s and 42.479 s |
| Native verifyMatch | 282.406 s |
| Development comparator including both exports and startup | **333.083 s** |
| Standalone gate under the default 12 GiB virtual limit | PASS, 72.447 s |
| Badge build | 97.8 s |
| Warmed badge, three single-core processes | 61.955, 58.562, 57.865 ms |
| Median against 64 ms | **58.562 ms** |

The gate reported 86,724 constants in the theorem closure with only `propext`, `Classical.choice` and `Quot.sound`. It emitted 22 duplicate normalized private-name diagnostics and returned PASS. One-second samples of the gate process peaked at 7,182,904 KiB resident and 12,332,968 KiB virtual. Both memory and verifier time are near local limits. A standalone gate, development comparator and badge measurement cannot establish a Yukon score.

The previous 457-module package passed a development replay in 330.020 s. Its cold build stopped in the superseded #674 terminal theorem `descendsBC` after 1,155.5 s with a deep recursion error. The 456-module package removes that obsolete certificate and gives the RS probability lemmas their own earlier imports. The final theorem remains `RecursionFast.Challenge.certified`.

## Earlier optimized candidate with 979 Lean modules

The earlier entry had 979 Lean modules (31,249,563 bytes), eight GNU assembly files (134,091,064 bytes) and a 160-byte claim. The 13 files under [replay](replay) apply before bundling. All 979 modules passed the incremental check, including the rendered `Solution.certified`. The unmodified source rule reported zero findings.

| Local phase | First complete build | Optimized | Optimized, pinned | Optimized, native comparator |
| --- | ---: | ---: | ---: | ---: |
| Challenge export | 2.666 s | 2.296 s | 4.250 s | 3.154 s |
| Solution export | 45.450 s | 49.897 s | 48.981 s | 43.270 s |
| Comparator verifyMatch | 603.722 s | 391.970 s | 388.649 s | 293.547 s |
| Entire development comparison | 659.277 s | 452.720 s | 453.961 s | **346.669 s** |

All four comparisons passed. The first three runs called the installed comparator through Lean’s interpreter. The last linked the same six compiled objects the comparator executable uses into a shared library and initialized it in Lean. The driver calls the same `Comparator.verifyMatch` on freshly generated exports in each run, including challenge comparison, axiom checks and full Lean kernel replay. The measured total includes both exports and process startup. The native run clears the 450 s development target by 103.331 s. The separate season harness times its own comparator invocation under a 600 s cap.

### Local harness outcome

A fresh stage reproduced all 988 files byte for byte. `rf-cert final --quick` found no source violations and linked a 33,203,248-byte executable. The deterministic archive SHA-256 is `7729e30ed6a27cfebe6dcd224f6c3c445fa062641a1bf8877b329d59ef45acf9`.

The sandboxed `rf-cert final` cold build hit the 1,200 s cap after 752 Lake build messages. It was rejected before the harness could run the comparator. This result cannot score. The incremental developer build reused 821 exact module closures and checked the other 158 in 950.7 s.

A separate gate check used the optimized staged objects. With the local 12 GiB virtual-memory limit, Lean failed to read a Mathlib file whose digest matched the organizer manifest. A diagnostic retry at 24 GiB passed in 78.765 s. The gate checked 87,022 constants and found just `propext`, `Classical.choice` and `Quot.sound`. Lean emitted duplicate normalized private-name diagnostics while compiling, and the gate returned PASS. The badge built in 93.9 s. The organizer manifest and compiled objects matched after linking.

The compiled badge accepted the signed 45,226-byte proof in three fresh single-core processes after the organizer warm-up. Times were 68.422, 117.013 and 121.623 ms. Their 117.013 ms median exceeds the 64 ms verifier cap on this machine. These measurements used the local release inputs and standalone badge, outside the scored runner.


### Narrower imports experiment

Adding `--narrow-imports` to `--candidate --fast-kernel` applies [six patches](narrow) to the inherited Lean sources. Three global tactic imports become explicit dependencies. Two downstream files import the rational function definitions and field simplification tactic they use. The unified potential bound uses monotonicity of addition on nonnegative reals. All assembly files and the claim are byte-identical to the main package.

The development build rechecked 381 affected modules. The complete 979-module tree passed the native comparator with 282.452 s in verifyMatch and **338.391 s** including startup and exports. The source rule found zero issues. The sandboxed cold build again hit the 1,200 s cap, after 782 Lake build messages. The standalone gate reached badge compilation but ran out of virtual memory at 72.847 s under the local 12 GiB address-space limit. The scored runner uses a cgroup, so local virtual memory exhaustion does not establish an official memory result. The 24 GiB gate and warmed badge timings above apply only to the main package.

## Declaration replay before and after optimization

The [module profile](candidate-before-modules.csv) and [slowest declarations](candidate-before-declarations.txt) come from a separate 440.133 s microprofile, with 40,528 definitions and proofs and 429.174 s summed module time. This profile starts with an imported environment. It omits the challenge comparison, export, imported library costs, and inductive replay. Its times cannot be subtracted directly from the full comparator run.

The [optimized module profile](candidate-after-modules.csv) and [slowest optimized declarations](candidate-after-declarations.txt) cover 40,548 declarations in 235.205 s wall time, with 224.318 s summed module time. This saves 204.928 s of wall time (46.6%). The largest remaining costs were Lvm6Inner4Node at 27.987 s and PackedBundle0881 at 24.272 s.

Use `--fast-kernel` when staging to apply the [replay patches](replay). They factor the batching and weighted-sum arguments through generic lemmas, extract the compact front layout as a list, and prove machine sequencing for variables before substituting the concrete programs. The native assembly and declared claim remain identical.

## Result for the optimized #674 base

The incremental rebuild checked 51 changed or dependent modules and reused 808 exact source closures. The rendered challenge and exported solution passed the installed comparator’s definition, axiom and default kernel checks. This covers the old WHIR terminal at logCap 2^120. The packed proof above supersedes this base-only result.

| Local phase | Seconds |
|---|---:|
| Challenge export | 2.054 |
| Solution export | 39.809 |
| Comparator verifyMatch, including parsing and kernel replay | 412.343 |
| Sum of measured phases | 454.206 |

The exports were reused after correcting the local driver. The sum excludes file reading, Lake invocations and sandbox setup. It is not a continuous harness run. This measurement is 4.206 s above 450 locally, or about 113 s above the more conservative local target calibrated on #901. The optimized packed comparison above uses a native comparator.

## Reuse from #901

The generator [reuse.py](reuse.py) extracts the source ranges from the checkout at 3d5149f. [reuse.sha256](reuse.sha256) pins those inputs. The following counts are theorem declarations, excluding the new bridge theorems and the generated per-band arithmetic proofs.

| Source | Reused result | Theorems |
|---|---|---:|
| BalancedProof7 and BalancedProof8 | Selection, RS rank and separator arguments, conditional moments and band union | 74 |
| Solution, lines 4–1391 and 1697–1723 | Mark witnesses, trial mixtures, integer enclosures, validity and coverage | 60 |
| Lvm6WhirTuple, lines 705–986 | Tensor update, descent, duplicate-position counting and pruning | 13 |
| CombinedCert, lines 1907–2047 and 3097–3495 | Locator, single-lane interpolation and selection of distinct points | 32 |
| CombinedCert, lines 2056–2810 | Log scan through point lookup, with a new proof for the initial machine state | 38 |
| CombinedCert, selected ranges through line 10207 | XIR interpolation, polynomial division and the loop over 32 columns | 153 |
| CombinedCert, selected ranges from 18703 through 19133 | Finite oracle assignments, swapping a fresh answer and uniform projection onto missing groups | 15 |
| CombinedCert, scanner and coordinate routines | Retention, distinct selection, scan and coordinate lookup | 34 |
| CombinedCert, selected ranges from 4955 through 6806 | Tape loads, four-round row folding, Horner table and equality test | 25 |

The earlier 217 declarations, 153 decoder theorems, 15 finite-table theorems, 34 selection and coordinate theorems and 25 row-check theorems cover independent parts of the certificate. They do not measure the percentage of the certificate completed. The generator adapts imports, namespace openings and the initial state. [CheckReuse.lean](CheckReuse.lean) checks the axioms of the main results.

| Layer | Positions | Degree bound | Agreement | List bound | Distinct points needed for recovery |
|---|---:|---:|---:|---:|---:|
| First | 5,242,880 | 32,773 | 143,313 | 2^65 | 32,782 |
| Middle | 3,145,728 | 2,051 | 14,280 | 2^66 | 2,060 |
| Last | 2,359,296 | 131 | 1,089 | 2^70 | 140 |

For four folds, the locator proof allows four bad points. The resulting quota is degree + 2 × 4 + 1. The proof assumes enough distinct visible points and a common agreement set. The opening and cascade lemmas establish these conditions for the packed protocol.

The old scanner uses the same BEEPv1D query and selects one of four little-endian 64-bit words. [DomainBridge.lean](DomainBridge.lean) proves that the XIR lookup from #674's parsed input equals the packed verifier's runLog on every in-range position under the tape bounds and unique log keys. A missing answer gives none. It does not assume that domain values are distinct.

The concrete XIR solver takes distinct coordinates and a contiguous 32-word buffer for each selected row. It reuses two polynomial banks, selects a denominator, divides and copies the recovered coefficients before moving to the next limb. The old first layer read just two columns. The packed machine processes all 32 on every layer. The reader copies the first matching raw path. It rejects a missing path and the probe discards missing coordinates. PackedOpeningLaw handles ambiguous and late paths. PackedJointExtractCore connects the decoded header, reconstructed stack and child output to the same witness.

## Replay measurements

The historical Yukon comparator for #674 took 587.3 s with the old log cap. The target is 450 s. The local microbenchmark [Profile674.lean](Profile674.lean) walks from the certificate, then rechecks each reachable entry definition or theorem with a fresh name in an imported environment. It omits Lake, export, the comparison, imported library declarations, and inductive replay. Its times cannot be compared directly to 450 s.

The first run timed 38,926 declarations across [612 modules](replay-modules.csv). Modules prefixed Lvm6Inner4 accounted for 120.927 s, or 43% of that total. Three exhausted the interpreter stack and were rerun successfully on a dedicated thread with a 128 MiB stack. Substituting those three timings into the per-module totals gives about 281.5 s. The script now uses that thread for the entire run.

| Declaration | Original local time | Optimized local time |
|---|---:|---:|
| midLeaf4Std_ok_120 | 11.135 s | 0.006 s |
| midPure4Std_ok_120 | 10.974 s | 0.017 s |
| finLeaf4Std_ok_120 | 10.790 s | 0.002 s |
| sizeFinal | 15.201 s | 0.013 s including helper lemmas |

Replacing the ladder conjunction with explicit component proofs took 34.059 s and was discarded. Individual projection tests then showed that comparing just the two final degree projections cost 10.818 s, and the query counts cost 10.880 s. The kernel compared two structures with different domain implementations. [ladder.py](ladder.py) supplies each shared numeral as the intermediate equality term. [PackedSize.lean](overlay/PackedSize.lean) proves the size inequality with arbitrary decoders before applying it to the concrete ones. This also leaves a sufficient 793,000-statement terminal IR budget for the same wrapper and the 255,000-statement inner decoder. Changing the wrapper requires rechecking that budget.

The next large costs are descendsBC (20.653 s), frontIRLeaf4_sem (10.907 s), decInner4_sem (9.304 s), frontIRPure4_sem (6.983 s) and qsigPure4_full_sound (5.382 s). The new terminal should eliminate the old descendsBC dependency. Count its replacement and all new BEEP dependencies before claiming a net saving. The inner semantics remain necessary. Factor their proofs at intermediate machine states and use explicit equalities for addresses and layouts.

After the full rebuild, the six targeted declarations in the actual optimized modules took 21 ms combined, consistent with the separate development tests. The two isolated changes save about 48.1 local seconds. For planning only, applying the [#901 calibration](../SECURE16.md) of 410.950 local seconds per 541.600 Yukon seconds gives a full local comparator target of 341.45 s. Applying that same factor to #674’s 137.3-second gap would require about 104.2 local seconds of savings. This leaves roughly 56 seconds beyond these changes before accounting for the difference between the two terminal arguments. The calibration depends on the proof mix, machine and harness version.

### Cost of the reused proof

A separate run rooted at the joint domain theorem, extractor point equivalence, recovery, scan costs, affine descent and locator rechecked 1,165 definitions and theorems in the new modules. The sum was 17.926 s. The numerical band certificates took 16.307 s (91%). The last layer alone accounted for at least 10.1 s. The domain scanner took 0.553 s and the generic RS and mixture modules took 0.727 s combined. This measurement excludes the inherited library and the later integration proofs.

Prioritize the last-layer integer checks when optimizing BEEP replay. Test certificates for shared trial results once per trial, then feed the results to each band. Measure before adopting the change. To estimate the net cost, profile the actual final theorem after the old terminal is unreachable. Avoid subtracting the whole Subfield32 family because the packed verifier still uses its field and front-end results.

### Conditional packed replay

The [optimized diagnostic profile](packed-replay-modules.csv) covers 31,226 declarations reachable from the conditional certificate and selected support lemmas through the sorted index and tape keys. It predates the address and binary search proofs. The run took 176.035 s wall time and summed to 166.902 s of integer-millisecond module timings. The three largest inherited modules were Lvm6Inner4Node (26.397 s), Lvm6Inner4XFront (24.757 s) and Lvm6Inner4XDesc (18.367 s). PackedBands took 16.042 s. These results identify optimization targets. They do not measure a closed candidate or establish a margin against the comparator cap.

The [packed-only profile](packed-only-modules.csv) of the 242-module build through `certificate_of_masks`, `input_layout` and `rebuild_after_lower` checked 5,461 declarations in 42.527 s wall time, summing to 38.067 s of module timings. PackedBands used 16.690 s, PackedBEEPReduction 2.115 s and PackedSolver 1.567 s. These results overlap the earlier profile and cannot be added to it. All 205 axiom reports in this build passed with only propext, Classical.choice and Quot.sound or a subset. This diagnostic omits the inherited declarations, export, the comparator and the later integration proofs.

## Probability and resource bounds

The generated PackedMarked module specializes the marked-family argument to the exact non-power-of-two domains in the table. For each layer, consider all maps from positions to 64-bit words. The event is the existence of more than the stated list bound of distinct polynomial tuples of the indicated degree, each agreeing at the required number of positions with the same received word. The marks must lie in a common support on which the sampled coordinates are injective. The support and tuples can be chosen after the draw. The theorem bounds the fraction of these maps by 2^-256. It includes the three repriced band covers with 22, 23 and 29 bands. It does not impose a distinctness condition on the whole map.

PackedDigest transports that count through a bijection from independent 256-bit answers to four little-endian 64-bit coordinates each. Its hidden-key proof also covers partial logs. PackedJoint bounds the fraction of complete digest assignments with any marked-family event or at least 16 repeat positions in any layer by 3 × 2^-256 + 3 × 2^-288. The 16 repeats count positions sharing a value with an earlier position. The table argument now allows adaptive revelations. It does not show that accepted folds fix a recoverable codeword or that ambiguity is sufficiently rare.

The current #674 collision accounting costs 19 × 2^120 / 2^256, or 152 units of 2^-139. Reserving one more unit for BadOff leaves 1,895 for the maximum of the two branch charges. The #901 accounting with three targets and 2,023 units uses different query layouts. Reusing its slot prices directly would overspend. The packed parameter checks use 1,895. PackedJointChargeLaw supplies the combined drift bound used by the final knowledge soundness proof.

The three XIR domain scans sum to 564 statements and at most 93 + 91t steps on a t-word tape. Decoder.columns_budget bounds the three 32-limb decoding loops together by 38,310 statements and 8,424,864,461,290 steps, including division and coefficient copies. The sorted index adds at most 824 statements and 2,751 + 7,600t steps. After sequencing, `certificate_of_indexed` leaves 753,292 statements and 272,981,392,768,776 + 309t steps for the three row loaders and the finishing stage combined. This is extractor-machine fuel, separate from prover time and kernel replay.

The three row-copy loops and fixed selection overhead consume at most 61,908 statements and 1,793,864,015,049 steps including sequencing. The remaining allowance in `certificate_of_load` is 691,384 statements and 271,187,528,753,727 + 309t steps. It covers the probes, restoration and output. Each probe runs once per domain position. The checked restoration code uses at most 40 statements and 40 steps per layer.

With the probe fixed, each position costs at most 187,451 + 44 × (degree + 1) steps before the selector overhead. Each probe occupies at most 22,951 statements. After adding one setup call to each layer, `certificate_of_probe` leaves 622,408 statements and 261,314,572,558,788 + 309t steps for setup and final output together. The setup must supply the sorted-index pointer, root, cutoff, challenges and descending monomial coefficients. The challenge region starts 64 words above the header base to avoid overlap.

## Assembled candidate

Run from the repository root in the Nix development shell after preparing the #674 base and integrated prover. Supply the organizer's Lean search path and set `COMPARATOR_HOME` to the built comparator directory. The assembly directory must contain the eight release sources.

```bash
p=submissions/final/packed674
python3 "$p/reuse.py"
python3 "$p/stage.py" --release --prover "$PACKED674_STAGE/prover" | tee .lake/674work/stage.log
stage=$(awk '$1=="stage"{print $2}' .lake/674work/stage.log)
python3 -I scripts/source-rule.py "$stage/entry/lean"
python3 "$p/comparator_plugin.py" "$stage/comparator.so"
export RF_COMPARATOR_PLUGIN="$stage/comparator.so"
python3 "$p/verify_stage.py" "$stage" --compare
bash "$p/profile_stage.sh" "$stage"
python3 "$p/package.py" "$stage"
```

The staged build checks the manifest and reuses a module only when its source and transitive entry dependencies match the cache. `compare.log` records the development exporter and comparator run. `candidate.timing` and `modules.csv` describe the separate declaration microprofile. The archive contains only `submissions/final/`. Extract into an otherwise empty submission directory to avoid retaining old modules. Use `rf-cert final` in a prepared checkout for the sandboxed build, comparator, gate, badge and native link.


## Reproducing the earlier component measurements

Run these commands at the repository root in the Nix development shell after the base archive and [front check](README.md) are ready. The reuse build requires the original #901 Lean source files at 3d5149f. All generated sources and objects stay under .lake/674work.

```bash
p=submissions/final/packed674
bash "$p/check_reuse.sh"
bash "$p/profile_replay.sh" profile120
RF_MODULE=CheckReuse bash "$p/profile_replay.sh" profile120
python3 "$p/ladder.py"
ps -eo pid,etime,rss,comm --sort=-rss | head
python3 "$p/compile_front.py" --fast-replay --jobs 2 Solution PackedVerifier
RF_TREE=fast120 bash "$p/check_reuse.sh"
RF_MODULE=CheckReuse bash "$p/profile_replay.sh" fast120
RF_MODULE=CheckReuse RF_INCLUDE_BASE=1 bash "$p/profile_replay.sh" fast120
bash "$p/profile_replay.sh" fast120 Std_ok_120 sizeFinal sizeBudget sizeWithInner
bash "$p/compare_exports.sh" fast120
```

The last command expects COMPARATOR_HOME to point at a built comparator and its lean4export dependency. It renders a challenge from #674's claim, exports both modules, and calls the installed comparator's verifyMatch. It does not run Lake's sandboxed builds, the source rules, the badge compiler, the gate, or the Yukon benchmark. The diagnostic runner uses Lean's interpreter for the driver. Its wall time is unsuitable as an official score.

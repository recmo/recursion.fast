# Lean verification of the public-position 7/6 prototype

See [the 14/11/9 opening, shared arithmetic and parity benchmarks](Opening76.md) for the current verifier work.

[PublicEntry76](PublicEntry76.lean) assembles the 12-column public verifier and its extractor. [Solution76](Solution76.lean.in) supplies the fixed 14/11/9 matrix and [refitted bounds](Refit76.lean.in) to prove `RecursionFast.Challenge.certified`. The theorem covers both outcomes of setup. The general fallback sends a witness and gives perfect completeness for arbitrary accepted signed children. The concrete generated entry compiled locally with only `propext`, `Classical.choice` and `Quot.sound`. Production files are unchanged. This certificate does not cover 15/11/9.

## Concrete claim

[claim76.json](claim76.json) declares per-query knowledge error 2⁻¹²⁸, completeness error zero, at most 16,384 verifier calls and extractor fuel 2⁴⁸ + 10,240t for a t-word tape. [LiveCertificate76](LiveCertificate76.lean) checks all four bounds. [PublicEntry76](PublicEntry76.lean) verifies the exact statement count.

| Component | Statements |
|---|---:|
| Fixed dispatch and legacy paths | 434,993 |
| Intermediate 7/6 decoder | 135,784 |
| Terminal prefix | 48,719 |
| Remaining terminal code | 425,847 |
| **Total** | **1,045,343** |
| Remaining capacity | 3,233 |

[PublicSetup76](PublicSetup76.lean) checks the compiled layout and guards once. The interpreter accepted all 52 blocks of the concrete template and the guards in 173.285 s, including 74.165 s for setup. The compiled badge has separate startup and timed verifier caps.

[PublicRecover76](PublicRecover76.lean) connects an actual accepting log to the signed-child relation and to the value decoded by the extractor. [PublicProject76](PublicProject76.lean) covers logs outside the extractor's tape domain by retaining the required queries and proving the restricted replay stable. [ChildJoint76](ChildJoint76.lean) accounts for both the intermediate and terminal branches.

## Reproducing the uncombined certificate

Use the staged private release tree and organiser libraries from [Release76](Release76.md) on `LEAN_PATH`. Set `LAKE` to the prepared organiser checkout, `RUN` to the recovered plan directory and `OUT` to the build directory with the joined 14/11/9 driver. From the repository root in the development shell, run the following sequentially.

```sh
src="$PWD/submissions/final/rs-guess/positions"
python3 -B "$src/speed_replay.py" "$OUT/kernel"
python3 -B "$src/price76.py" "$LAKE" "$OUT/kernel" "$OUT/radius76" --jobs 1
bash "$src/certify76.sh" "$OUT/kernel" "$OUT/radius76" "$OUT/r14/src" "$RUN" "$OUT/cert76"
```

The staged solution uses a 224-byte initialization request, including the two digest chain endpoints. The first layer discloses 192 bytes per row and hashes 224 bytes with the 32 restored zero bytes included. The five-byte header makes a 229-byte oracle query. The terminal machine checks the public layout. Historical signed files with the old seed or row hash cannot be reused for badge timings.

## Staging under the source caps

[pack_lean76.py](pack_lean76.py) combines adjacent modules in dependency order, strips comments, and encodes the four matrix strings with LZ4 and URL-safe base64. [CompactData76](CompactData76.lean) decodes them before the same checked setup. All four decoded values matched the original strings under the interpreter. Both versions of `Solution` compiled against the staged dependencies and had the same three axioms. The uncombined version passed the local organiser Gate, which checked 118,640 constants and compiled 5,830 definitions and main. Gate printed duplicate normalized name diagnostics and returned PASS. The local Gate run used the existing staged libraries.

Use [release_public76.sh](release_public76.sh) for the AVX2 build with the bound seed, padded first-layer hash and restricted transport. `BASE` is the staged private `work/tree/submission`. `LZ4` points to liblz4.so. The command creates a new scratch checkout and runs the harness quick check.

```sh
bash "$src/release_public76.sh" "$BASE" "$OUT/radius76" "$OUT/cert76/DynamicMatrix76StaticData.lean" \
  "$OUT/avx76" "$LZ4" "$OUT/public-release"
```

This quick check covers the source rule, challenge rendering and assembly link. The combined files still need a clean `rf-cert final` build and comparator run, followed by a fresh timed and secure stream for the badge.

## Local validation of the grouped sources

The final source tree contains 1,024 Lean files totaling 33,343,271 bytes. All 1,024 compiled against the staged organiser dependencies. For each reused result, the source was compared byte for byte with the final grouped file. The grouped `certified` and `extractor_size` closures both reported only the standard three axioms. The separate development replay covered 878 unique modules across two runs, including the public proof, generated radius files, both static data representations and the concrete solution. The first run stopped at the local diagnostic time limit after 622 modules. The second finished with 257 modules, including the replacement static data module.

The organiser Gate passed the grouped `RecursionFast.Challenge.certified` closure of 119,332 constants, compiled 5,830 definitions and main, and generated the badge C source. The tool printed 20 duplicate normalized declaration diagnostics and exited zero. The final AVX2 archive passed `rf-cert final --quick` with zero source findings. The linked binary matched the local 48,164,584-byte executable exactly. The rendered declaration matched the grouped solution. The archive SHA-256 is `e711d0ad7d7bb01e592181fcb63150b03982f4992b71089070321a71213a517e`.

The clean harness attempt on an earlier grouping stopped at 1,108.6 s. It reported three source failures and a read-only error on Mathlib's `Analysis/Convex/Slope.ir.sig.hash`. The source fixes were verified by compiling the remaining modules outside the timed harness. No change was made to the harness. A direct compilation and Gate run do not establish that the package meets the 1,200 s build or 600 s comparator caps.

## Checked results

| Module | What the kernel checks |
|---|---|
| [RouteSound](RouteSound.lean) | When the gate is active, each of the four words of every disclosed digest is constrained. Bit slicing across word boundaries gives the exact leaf length, node lengths, selected sibling slots and cap equations used by master's four-way opening proof. |
| [RouteTrace](RouteTrace.lean) | Direct table and route satisfaction imply `LaneLink4` and padding. Static schedule checks establish 1,624 entries, 277,144 hashed bytes including the trace tag and the two opening ranges. |
| [Route76](Route76.lean) and [Disclosure76](Disclosure76.lean) | The actual [generator](Matrix.lean) uses the proved `publicLinks` definition. Its enabled constraints imply agreement with four decoded words at each of entries 1151–1157 and 1451–1454, the exact encoded trace, and the 31 and 20 positions computed from the decoded answers. `disclosed_sound` explicitly requires the continuation to recover a satisfying memory. |
| [Coefficients76](Coefficients76.lean) | For every position and field input list, the reference generator's 7 coefficients give `highEvalF` and its 518 coefficients give `fpolyEvalF` after field conversion. The reference uses the checked vanishing table and novel basis directly. |
| [SparseLift76](SparseLift76.lean) | Sparse substitution commutes with evaluation. If the packed selectors agree with the expanded selectors, satisfaction after the release pass and two additional passes is equivalent to satisfaction on the lifted memory. No distinct-position or nonzero-coefficient assumption enters this identity. The concrete setup uses the symbolic checks in [DynamicMatrix76Ready](DynamicMatrix76Ready.lean). |
| [Dispatch76](Dispatch76.lean) | The 7/6 child uses at most 1,624 queries. The combined dispatcher uses at most 16,384 on any oracle. A failing budget guard bounds the terminal at 1,144 or 1,170 calls including disclosure and initialization. General witness sending gives zero completeness error for every witness of the resulting relation. The signed child theorem characterizes acceptance for both statements using the very same signed file. |
| [Seed76](Seed76.lean) and [Log76](Log76.lean) | The 159-byte prefix of the 224-byte initialization query binds the initial answer, schedule, statement and disclosure injectively. Acceptance via `runLog` implies all nine continuations, the initial query and the seed use the first matching answers from that same log, followed by successful residual verification. This implication does not assume that arbitrary signed children use a functional oracle. |
| [Recover76](Recover76.lean) | For every accepting logged terminal run, reconstruct both public arrays of lengths seven and four and the exact starting state consumed by the reader. The executable function uses the schedule, statement, proof and first answers in the log. It takes no verification key. |
| [OpeningLog76](OpeningLog76.lean) | Acceptance implies the scheduled transcript, commitment and terminal checks. Log recovery of the nine omitted coefficients succeeds unless two distinct queries share a digest. |
| [CaptureLog76](CaptureLog76.lean) | The shared arithmetic consumes exactly the transcript events and determines the scalar target. The projection equation still depends on the supplied matrix evaluator and projection. |
| [Bridge76](Bridge76.lean) and [Project76](Project76.lean) | The shortened physical routing and inverse agree. Sparse projection equals dense evaluation including padding and repeated addresses. |
| [Link76](Link76.lean) and [FrontWeight76](FrontWeight76.lean) | Lean computes the link contribution. Given the three-block split and low polynomial, it agrees with the existing front weight. Outside the batching loss set, equality of the batched claim implies the sparse functional on the extracted stack. |

## Local checks

The reference matrix on the [saved signed child](Recovered.md) had 1,896,644 entries and 102 linear form sites. Both the entire matrix and the auxiliary file compared byte for byte with the original generator. The compiled intermediate reader accepted both statements in 3.985 s and 3.884 s after startup checks. The reader also rejected the mutation cases. Those measurements cover intermediate replay only. The final badge has a separate 64 ms cap.

[TestDispatch76](TestDispatch76.lean) reads the saved signed packet format. With `CHECK_PREFIX_ONLY=1` it checks the first eleven calls for both schedules against the actual child answers, rejects a switched schedule, truncation, surplus entries and disclosure mutations. Its fixture continuation checks the inputs delivered to the residual reader. It cannot verify a final proof. The independent Rust reader checks the full signed files.

The [recovered build](signed.sh) includes the new modules in [shared kernel replay](speed_replay.py). From a recovered experiment directory containing the staged libraries, saved stream and `kernel` overlay, repeat the focused tests in the Nix shell with

```sh
src="$(git rev-parse --show-toplevel)/submissions/final/rs-guess/positions"
export LEAN_PATH="$PWD/kernel:$PWD:$LEAN_PATH"
lean -j1 -s524288 --run "$src/../RadiusReplay.lean" Matrix Chain Replay Checks Recovered \
  RouteSound RouteTrace Route76 Disclosure76 Dispatch76 Seed76 Log76 Recover76 SparseLift76 Coefficients76
CHECK_PREFIX_ONLY=1 lean -j1 -s524288 "$src/TestDispatch76.lean"
```

## From acceptance to the opening log

[Evidence76](Evidence76.lean) starts at the real special and final tags. On a log outside FullBad it proves that the selected template passed validation, the recovered digest arrays have lengths seven and four, the restored 144 bytes complete the extractor body, and all three opening blocks are observed on that same log. The missing 144 bytes are taken from the unique query with the committed digest. The proof uses the actual front, dynamic matrix, point dimensions, projection and terminal tests. See [OpeningTrace76](OpeningTrace76.md) for conditional row recovery and [DynamicMatrix76](DynamicMatrix76.md) for the symbolic comparison.

[LinkDecoded76](LinkDecoded76.lean) decodes both words of the relocated accumulator pairs. Satisfaction of the 974 translated product gates implies the original group identities when the singleton inputs agree. [Batch76](Batch76.lean) relates the joint sparse weight to decoded sponge, typed, bit-plane and link terms outside the initial batch loss event.

[BitValue76](BitValue76.lean) connects the 13 bit planes to the original typed point, then combines their 32 Frobenius slices with the sponge claims at both ends of halving. [Scalar76](Scalar76.lean) proves the corresponding evaluation formula for the sparse typed windows.

[Machine76](Machine76.lean) changes the intermediate proof length selector from 166,408 to 161,872 bytes. [Legacy76](Legacy76.lean) proves that ordinary accepted proofs still select the appropriate extractor. [Branch76](Branch76.lean) reduces both special cases to the new child and terminal programs. Their combined size must fit 613,583 statements after the 434,993 fixed statements. [Certificate76](Certificate76.lean) assembles a conditional CertificateR with zero completeness error and a per-query bound of 2⁻¹²⁸. It requires the two program contracts, their size bound, a log loss budget, a mask law and recovery for every verifier key.

An incremental replay through BitValue76, Branch76 and Sponge76Authenticate checked 124 research modules in 11,743 ms. The 25 inspected theorem closures used only propext, Classical.choice and Quot.sound. This excludes the imported private base.

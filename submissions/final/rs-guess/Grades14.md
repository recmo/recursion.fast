# 14-column grading experiments

The certified starting point is commit `7059e2f`. Its archive, signed
fixture and verifier digests are recorded in [Opening14.md](Opening14.md).
Keep `TERMINAL_DRAWS=15-12-9` for the conservative widths. The new
candidate uses `TERMINAL_COLUMNS=14 TERMINAL_DRAWS=15-12-9-graded` with
the same release and matrix inputs. Its assembly marker selects the
matching package generator. Neither experiment changes the default entry.

## Verifier baseline

The archived compiled badge and five-step fixture matched their recorded
digests. On the i5-14500 the same check gave the following local times.
`check_final.py` selected the highest permitted CPU in each run. Both
batches rejected a one-bit statement change, the first child statement
and a last-byte opening mutation.

| CPU | Verification (ms) | Median (ms) | Startup through warm-up (s) |
| --- | --- | ---: | --- |
| 19 (efficiency) | 75.316, 77.206, 77.454 | 77.206 | 11.419–12.074 |
| 4 (performance) | 49.697, 50.978, 51.777 | 50.978 | 7.618–7.769 |

A separate CPU-time profile sampled the executable at 1 ms intervals.
Of 5,108 samples over 100 repeated valid requests, 742 were in
`dotGFArrUGo`, 241 in `FK.mul`, 193 in `buildLoValsUGo`, 184 in the
`factoredGather` closure and 182 in `evalGroup2LUGo`. At startup through
the first valid request, 839 of 7,402 samples were in the small-object
allocator and 467 in list reversal. These are exclusive instruction
samples. Inlining and shared callees prevent assigning them directly to
protocol phases. Repeated requests do not count as judged timings.

The [shared-round entry](https://github.com/Layr-Labs/recursion.fast/pull/1183)
has an identical `Lvm6VPhiE8.lean`. Its additional two-level odd-twin
plans do not apply to the plain gathered block in `UnifiedDotDirect`.
The original C emitted a call to `terminalPad` inside the recovery row
loop. The updated loop takes a precomputed padded array. The two Lean
definitions are definitionally equal. No latency saving is assumed.

## Whole bytes

`grades.py` uses each layer's actual draw count, allowance and ticket.
For remaining depth r it finds the first width b satisfying both

```
1895 * 2^238 * ((a + 2^r)^q - a^q) <= bank * 2^b * a^q
(33 * 2^51 * ticket + 4440) * 2^139 <= (1895 - bank) * 2^b
```

The existing top-band proof takes over at 248 bits. The root stays
256 bits. At bank 1841, rounding up to bytes gives the following exclusive
upper bounds on r.

| Layer | 29 bytes | 30 bytes |
| --- | ---: | ---: |
| 0 | 7 | 14 |
| 1 | 4 | 11 |
| 2 | 1 | 8 |

The reader, header, pair hashing, log lookup and selector use the same
grade at a given node. The exact mean first-ticket saving is 380.614
bytes under independent uniform 40-bit words. The calculation counts a
sibling once per live path frontier, including ragged shallow leaves.
The tags change actual challenges. Savings on a single fixture can differ.

## Simulated holdouts

All columns below give mean proof sizes in bytes. Training used 100,000
samples with seed 401 and the original 48-window horizon. Each holdout
used 50,000 samples. The per-layer bit streams round up independently.
For each target the estimated saving shifts the original 38,388-byte
bonus threshold. Modeled trials include mandatory draws and optional
windows. They are not prover timings.

| Format | Target | First, seed 769071 | Selected | First, seed 2950122 | Selected |
| --- | ---: | ---: | ---: | ---: | ---: |
| Whole bytes | 38007 | 38536.66 | 38048.55 | 38536.57 | 38047.95 |
| Bits, 1841/54 | 37846 | 38374.62 | 37887.37 | 38374.53 | 37887.14 |
| Bits, 1583/312 | 37819 | 38348.03 | 37860.71 | 38347.94 | 37860.44 |
| Bits, 1600/295 | 37817 | 38346.12 | 37859.90 | 38346.03 | 37859.70 |

Run in the Nix shell with NumPy and SciPy on the Python path.

```bash
r=submissions/final/rs-guess
python3 -B "$r/test_joint.py"
python3 -B "$r/grades.py"
python3 -B "$r/stopping.py" --graded --recover --target 38007
for b in 1841 1583 1600; do python3 -B "$r/bit_trial.py" --bank "$b"; done
rustc --edition 2024 --test "$r/bit_labels.rs" -o .lake/test_bits
.lake/test_bits
lean "$r/BitLabels.lean"
```

## Experiments outside the scored package

The [bit-label entry](https://github.com/Layr-Labs/recursion.fast/pull/1161)
keeps the first 192 bits and clears low bits of the final 64-bit word.
The Rust experiment does this before hashing a parent. An opening emits
the retained bits in increasing order and pads only the end of each
layer. The reader rejects nonzero padding. `bit_trial.py --stage DIR`
takes a fresh short terminal after `stage_opening.py --terminal`. It
does not generate an assembly marker. `BitLabels.lean` checks the
per-depth inequalities and proves round trips for bounded packed
integers. The combined trial below checks authentication on a native fixture.
The full extractor and soundness link remains open.

Scanning all positive integer splits of 1,895 gives an unrounded saving
of 572.056 bytes at 1600/295, compared with 570.221 at 1583/312 and
543.290 at 1841/54. This optimizes expected first-ticket bits, before
byte rounding or selection. The two more aggressive splits differ by
less than a byte on average after selection in these holdouts.

`SharedLayout.lean` checks the two shared blocks against the shape of the
message schedule, retaining the five one-element Frobenius halvings.
The shared front has 222 field elements after its 816-byte header,
91 nonces and 659 used nonce bits. Six nonce bytes fit inside the initial
eight bytes. Rounding the rest to 64-bit words gives 80 trailing bytes,
so the total is 4,456 bytes. The measured fixed saving is 1,344 bytes.
The replay uses 271 spans instead of 325. The experimental
`SharedLayout.capture` passes the transformed point to the existing
compact matrix, returns the original witness point, and retains the
five halvings. `compact_shift` (in namespace
`Packed674.Shared`) proves the reweighted sum identity for the actual
substituted matrix under the existing live guard and nonzero scale.
The shared round proofs and machine checks are described below.
The full certificate remains open. No scored dispatch reaches this experiment.

For the differential codec test, compile BitLabels, SharedLayout,
SharedCompact and SharedShift in order, writing their .olean files to a
scratch directory on LEAN_PATH alongside the packaged dependencies.
Then from the source directory run the following in the Nix shell.

```sh
rustc --edition 2024 --test shared_codec.rs -o "$scratch/shared_codec"
SHARED_FIXTURE="$scratch" "$scratch/shared_codec"
lean --run CheckShared.lean "$scratch"
```

The native test round-tripped 16 fixtures and rejected overflow at
every nonce slot. The Lean expander reproduced all 5,120 logical
bytes of the first native fixture and rejected truncation and each
of the 29 nonzero padding bits.

## Native kernel comparison

[PR 1180](https://github.com/Layr-Labs/recursion.fast/pull/1180) and
[PR 1184](https://github.com/Layr-Labs/recursion.fast/pull/1184) target
the recursive prover. The 14-column terminal stages a pinned snapshot and
the package copies prebuilt recursive tiers. Editing `prover-src` alone
does not rebuild those tiers. The local terminal crate does not call
`prove_four_core` or depend on `r3sponge`. Its unified tree path calls
`fill.claim_all()` before `prove_tree_live`. The deferred worker in this
pin is AVX-512 only, so the AVX2 checkpoint cannot provide meaningful
measurements for the proposed work stealing.

Run `taskset -c 4 bash submissions/final/rs-guess/bench_positions.sh .lake/position-run`
with a fresh directory on this host. The benchmark uses the same
PCLMULQDQ and VPCLMULQDQ field backend, inputs, weights and challenges
for both versions. It compares all nine rounds and both folded tables
for two, four, six and eight halves. It then alternates order for 16
pairs of 512 iterations with six halves. There are no oracle calls in
this kernel. The baseline uses the code at `7059e2f`. The new code
accumulates three unreduced weighted products at zero, one and infinity.
In characteristic two their sum gives the linear coefficient.

An isolated AVX2 run on CPU 4 had medians of 58.896 μs before and
31.626 μs after, with a median paired reduction of 46.39%. The executable
contained VPCLMULQDQ instructions. This is a microbenchmark only.

## Whole-byte certificate at d2e2932

The complete local `rf-cert final` run returned `ok` with no rejection or
provisional reasons. The clean build took 1,010.4 s, the comparator and
default Lean kernel 436.6 s, Gate 76.7 s and badge compilation 100.4 s.
Gate reported only `propext`, `Classical.choice` and `Quot.sound`.
Its 18 duplicate normalized-name diagnostics also appear in the baseline
log. All 544 archived files matched their manifest. The prover linked to
41,912,120 bytes.

- Archive SHA-256 `09c40cb7cd4914415ccc1ff3eb43cbac55e6f7db8d1a4f7fc927a66b5f6f4c9c`
- Badge SHA-256 `dfb664079e186b900b61fdb316c95a86a2dad8c27a8a56f739a0f795f2c4987d`

The proof retains the 487,841 bound on terminal IR size, the 1,048,576
program limit, the 16,384 query limit, fuel 2^48 + 8192 t and per-query
error 2^-128 at logCap 2^120. The run did not measure a Yukon score.

## Repricing the selected paths

Run `python3 -B submissions/final/rs-guess/audit_paths.py proof-5.bin`
with `--graded` for the new variant. The script walks the signed query
trace, checks parent order, child projections and tags, then compares
every missing sibling with the proof including the 600 bytes stored in
nonce slots and spare row space. Five mutations spread across the main
path and spill area all failed the byte comparison.

| Signed fixture | Siblings L0/L1/L2 | Conservative bytes | Graded bytes | Same-path reduction |
| --- | --- | ---: | ---: | ---: |
| Archived | 278 / 205 / 155 | 19,598 | 19,216 | 382 |
| Local graded | 286 / 207 / 159 | 20,030 | 19,650 | 380 |

Both have 18,856 other bytes. The local graded proof was 38,506 bytes,
52 more than the archived 38,454 bytes. Repricing holds the paths fixed,
while a new oracle and new header tags change the actual paths.

## Local five-step replay and badge

The development AVX2 terminal ran with the Nix dynamic loader and the
existing checkpoint prefix on seed `compact-L0-ab`. All five signed files
matched byte for byte. The service replayed 9 signatures, with 0 refusals
and 0 mismatches. The final file was 172,382 bytes, with 1,085 queries.
Its SHA-256 was
`ec43309c3dcd04f8a419bcdf99e92eb07965827808e4fb3f9020d170913865eb`.
The prefix used a fallback tier on this CPU. The 644.549 s timed and
657.805 s secure totals are functional checks only.

The digest-checked graded badge accepted the final file in all six judged
local processes. On both cores it rejected the statement bit flip, first
child, opening bit flip, changed signature, changed Merkle authentication
path, changed oracle answer, truncation, trailing byte and oversized
length. Run the existing `check_final.py` with `--steps 5` and pin each
core separately.

| CPU | Verification in run order (ms) | Median (ms) | Startup through warm-up (s) |
| --- | --- | ---: | --- |
| 4 | 57.291, 50.148, 51.348 | 51.348 | 9.004–9.447 |
| 19 | 184.581, 75.450, 75.795 | 75.795 | 12.819–13.166 |

The third decimal is rounded. CPU 19 exceeds the verifier limit. The
different fixtures and run conditions preclude attributing the timing
differences to the grading or recovery changes.

## Parallel sponge lanes

The [parallel prover](https://github.com/Layr-Labs/recursion.fast/pull/1180)
assigns whole Y lanes to workers. The local variant fills spare capacity
and sets the vector length after the workers join. A differential test
compared every element with `7059e2f` for both SP17 and shape B.
On the AVX2 host, 24 alternating pairs of 64 calls on the same shape B
stack gave median 145.84 µs serial and 28.79 µs parallel. A second batch
gave 143.17 and 21.79 µs. All 48 pairs favored parallel filling.
Reproduce with
`taskset -c 0,2,4,6,8,10,12,13 bash submissions/final/rs-guess/bench_virtual.sh .lake/virtual-run`
in the Nix shell with a fresh output directory. These are isolated
eight-worker timings. The staged recursive assembly remains unchanged.

## Call stacks on the archived badge

Run `taskset -c 4 python3 -B submissions/final/rs-guess/badge_sample.py "$loader" "$badge" "$stream"`
using a local glibc loader and the cached sampler from `badge_sample.c`.
The default sampler is `.lake/sample2.so`. Use `--sampler PATH` for an
existing library elsewhere. The diagnostic preloads a 1 ms CPU timer
outside the harness. It warms the unwinder before sampling and reads
the unstripped executable's symbols with nm. Stack sampling can perturb
timings. Use separate clean processes for acceptance and timing.

Of 7,449 samples through the first valid response, 7,093 contained the
badge initializer. Checked matrix construction accounted for 2,027,
including 1,059 in validation. Leaf and pure program guards accounted
for 873 and 787 respectively.

| Frame on the stack | Samples in 100 more valid requests | Share of 5,064 |
| --- | ---: | ---: |
| Signature verification | 22 | 0.4% |
| Trace bytes | 12 | 0.2% |
| Replay prefix reconstruction | 209 | 4.1% |
| Compact front | 1,762 | 34.8% |
| Direct public matrix evaluation | 695 | 13.7% |
| Opening row reader | 24 | 0.5% |
| Merkle ascents | 54 | 1.1% |
| Final opening layer | 52 | 1.0% |
| Nine-coefficient recovery | 11 | 0.2% |
| Final projection check | 2,623 | 51.8% |
| Lane contractions | 1,193 | 23.6% |
| Routed page construction | 184 | 3.6% |

Counts are inclusive. For example, matrix samples also count toward
the compact front. Inlining and the continuations between oracle calls
split logical phases over multiple frames.

## Certified verifier changes at e9a7e95

The archive changed only ColumnProjection and JointMachine relative to
the first graded package. It caches the 64 products of four limb and
sixteen lane weights, and reconstructs the prefix with verified UInt64
loads and direct byte appends. The fallback handles irregular slots.
The full build took 993.4 s, comparator and Lean kernel 439.1 s, Gate
76.6 s and badge compilation 100.0 s. The result was `ok` with no
provisional or rejection reasons and the same bounds and axiom set.
The 18 normalized-name diagnostics persisted.

- Archive SHA-256 `a995a4899634214e926f4d0cd233e6107116bb6473b9733911aeac4e81312d4e`
- Badge SHA-256 `5ba7f79f1d0bd6edc1e7fabd2d85eec97c6f87bdbde6abb3819ed47efd33ab23`

This badge accepted the identical graded fixture in six processes and
rejected all nine negative cases on each core.

| CPU | Verification in run order (ms) | Median (ms) | Startup through warm-up (s) |
| --- | --- | ---: | --- |
| 4 | 50.961, 48.465, 48.840 | 48.840 | 8.905–9.360 |
| 19 | 71.719, 73.575, 72.140 | 72.140 | 12.651–12.819 |

The medians improved by 2.51 and 3.65 ms on the same input. These
are sequential batches, with both changes together. CPU 19 still
exceeds 64 ms. In a separate 4,771-sample profile over 100 checks,
10 samples contained replay prefix reconstruction, 114 routed product
construction, 1,146 lane contraction and 690 direct matrix evaluation.

## Shared front proof status

The independent experiment now proves `Packed674.Shared.gridSpec` for
substituted columns, the shared rounds and five compact halvings.
`capture_twin` connects the executable Lean capture to that specification
under the existing guards. A clean run of `verify_shared.sh` built 17
modules, checked the Rust fixture in Lean, and printed only propext,
Classical.choice and Quot.sound for the grid, shift and twin. To reproduce,
set LEAN_PATH to the packaged dependencies and pass a fresh output directory.
This is a local component proof. The scored entry still uses separate
sumchecks. The extractor and full certificate have not switched schedules.

## Native shared-front trial

`stage_shared.py` installs the shared reductions and codec in a fresh
copy of the graded terminal source directory. Use `--fixture` for the
standalone intermediate reader. Its arguments are a signed J file,
an existing output directory and a 32-byte development key in hex.
The executable checks the intermediate signature, both stack dot
products, every shared round, the opening and all recorded oracle answers.

On the archived J file with SHA-256
`b585715715d8f2b53ab96d8e25bb764759484eca0cdefc680757ea972435e6db`
and the SHA-256 of `terminal-layout-comparison/0` as the development
key, the terminal emitted 36,664 bytes and 1,015 queries. Its path
lengths were 8,371, 6,113 and 4,668 bytes. The fixed payload was
17,512 bytes, exactly 1,344 below the graded separate front.
The output SHA-256 was
`0cdc138337c6dfb6400a103664256f0fd5424bfbd1890be051e430fcd4d0c11f`.

`CheckSharedReader.lean` ran the complete unsigned sequence, including
public projection, and rejected six byte mutations and a shortened
trace. Use the graded TrialReader dependency and the shared modules.
The test terminal is unsigned. This measurement is independent of the
graded badge above. The scored entry does not dispatch to this reader.

The shared nonce crossing differs from the original split. Slot 135
reads one low bit at offset 55 and six bits from word 547. The
`SharedPrefix.read_word` proof checks the XIR prefix program against the
slot semantics. Its size bound is 60,682 statements and cost bound is
82,902 steps. These are bounds for prefix recovery alone.
`CheckSharedPrefix.lean` matched all 2,020 words to the expanded verifier
prefix on that native fixture, followed all 271 Fiat–Shamir answers and
recovered the same nine coefficients as the tagged log lookup.

## Shared path audit

Run `audit_paths.py --graded --shared` with a signed file or a directory
containing `terminal.bin` and `terminal.trace`. The audit checks the
serialized paths independently of signature and verifier acceptance.
It matched all 19,152 sibling bytes on the unsigned fixture and all
19,221 on the five-step timed output with file SHA-256
`f7fb504616357396e8fc66238e727163b8b4c7c560e32a05e23d06e450902a93`.
The latter has 36,733 proof bytes, 1,017 queries and paths of 8,370,
6,082 and 4,769 bytes. Both have 17,512 fixed bytes. Five mutations
in each proof, covering a nonce, a spare row suffix and three main
path bytes, failed the serialization check.

On the timed output's exact paths, 1841/54 bit packing would occupy
19,060 bytes. The two other splits would occupy 19,033 and 19,031
bytes respectively. This holds positions fixed. Rebuilding the trees
changes oracle answers and positions.

## Signed shared replay

The five-step local development replay produced byte-identical timed and
secure files, with nine signatures, nine replays, zero refusals and zero
mismatches. The secure run issued 173,371,405 queries. The recursive
fallback took most of the 655.131 s timed and 671.179 s secure streams.
These are functional checks on the i5 host and cannot estimate Zen 4
performance.

With the graded submission dependencies on LEAN_PATH, pass a fresh
output directory followed by `--signed KEY FILE STATEMENTS` to
`verify_shared.sh`. Use absolute paths to the stream's `vk.hex`,
`proof-5.bin` and `statements`. Both Lean checks validated the trace
signature. The prefix check matched all 2,020 words, 271 answers and
nine coefficients. The reader accepted the 36,733-byte argument and
rejected six byte changes and a shortened trace. Neither check uses
the badge dispatch or establishes the full shared certificate.

## Machine specialization for shared rounds

`shared_chain.py` generates `SharedChain.lean` from the joint scanner,
shared prefix and tagged input proofs. The high polynomial offsets are
5,464, 10,336 and 14,440 bytes. The answer tag starts in tape word
1,938 including the input header. The three groups of challenge pairs
begin at answers 150, 202 and 254. The scanner preserves its 2,236-word
window with 216 trailing zero words. The kernel checks that all 271
replay spans end inside the first 2,020 words.

Lean checked the scanner stage semantics, framing, challenge copies,
replay target equality conditional on the prefix check, tag reads,
terminal size at most 487,841, full program size at most 1,048,576
and `Computes` at the original fuel bound. The printed dependencies
were propext, Classical.choice and Quot.sound. These resource and
conditional semantic theorems do not yet imply knowledge soundness
for the shared reader. In particular the reader must establish the
scanner's history hypotheses on good logs.

## Combined shared and bit-packed trial

Stage `bit_trial.py --bank 1841 --stage DIR` before applying
`stage_shared.py --fixture DIR` on a fresh opening. The development
fixture uses the same archived signed intermediate and oracle fixture
as the shared-front trial. Run `verify_shared.sh OUT --bits ABSOLUTE_DIR`
with the native output directory and graded dependencies. The independent
serialization check is `audit_paths.py --shared --bits 1841 DIR`.

The unsigned terminal SHA-256 was
`a22ff3a9527117497e9e911b8ae4d9a1097fe1cea799e5bb3e407063b13c50c6`.
Lean accepted 36,695 bytes and 1,021 queries, rejected the six mutations
and shortened trace, and matched the prefix, nine coefficients and log
lookup. The three layers used 8,363, 6,125 and 4,695 sibling bytes.
The Python check matched all 19,183 bytes and caught each of the 14
individual padding-bit mutations, including the final spill byte.
`BitPaths.finish_iff` proves that the Lean reader advances exactly to
the byte boundary and requires all skipped bits to vanish.

These paths would cost 19,342 bytes at the graded byte widths and
19,724 at the original conservative widths. The same-path savings are
159 and 541 bytes respectively. Against the 36,664-byte native shared
fixture the actual size increased by 31 bytes because the changed
commitments selected different paths. The combined reader is an
experimental verifier. There is no compiled badge measurement for it.

## Recursive tree regression check

The existing P17 standalone replay test failed the first layer's final
identity on both the original `7059e2f` source and the local tree branch
with identical field values. It used the sampled coordinates in the last
three first-layer position rounds. The digest-only P17 prover binds those
coordinates to zero. The test now verifies that all weights outside the
four lanes vanish, checks all nine field elements in the three messages
are zero, consumes each challenge, and binds zero. The final identity and
all other checks remain in place. All four original tests passed when
only this test correction was applied to the archived source. The change
is confined to the submission's Rust tests.

## Cooperative tree filling

The P17 source already starts one fill worker during witness generation
and a second during commitment. The new `tree-steal` feature also lets
the main thread claim 512-row blocks while waiting for the upper stack
worker, checking readiness between blocks. It uses the existing atomic
claim counter and fences once per participating worker. Both P17 stack
allocation paths are covered. This is opt-in in the maintained source.
The default AVX2 backend completes the witness eagerly, so it cannot measure
a work-stealing gain. The AVX-512 path has been compile checked only.

The separate `tree-defer` feature moves the join from the start of the
tree proof to immediately before the first reduction reads the witness.
The transcript head takes its shape from the tree. The callback
completes outstanding blocks and joins both background workers before
returning the witness. The new comparison checks the full proof body
and ordered query/answer trace against eager evaluation on identical
blocks, header and key. All five tests passed in the AVX2 release
build with VPCLMULQDQ. Both architectures passed release cargo checks
for P17 with neither, either and both options. The prebuilt recursive
assembly remains unchanged. No timing gain is claimed.

The current stream already prepares a copy stack while signing and
overlaps the leaf signature with setup. The extra Shape B stack and
typed buffers prepared by #1180 would be consumed by `prove_b`.
The unified compact terminal does not call that routine. Preparing
those extra buffers there would allocate memory without a consumer.

## Conditional extraction and guard checks

`shared_accept.py` specializes the opening and draw proofs to either
reader. On logs outside `FullBad`, acceptance implies that the tagged
load recovers all 101 polynomial entries and preserves memory outside
the destination. This connects nine-coefficient recovery to the actual
machine load. The experimental dispatch leaves nonterminal tags alone,
checks the window, all root slices, early high blocks, key and padded
prefix, and has the same 16,384-query bound on every oracle function.

The guarded dispatch accepted the signed whole-byte proof and the
unsigned 1841/54 bit fixture in Lean. It rejected changes to the key
and truncation to 19,637 bytes for each. The tests use the Lean runner.
The full good-log argument and compiled badge still require integration.

## Transcript and machine agreement

Both clean builds of `verify_shared.sh` now include the generated history
and replay modules. The verifier requires at least 17,888 bytes after
decoding so the fixed scanner window fits. Acceptance with the layout
guard on a log outside `FullBad` now yields one execution covering the
front, rows, projection and scanner. In that execution the machine
installs all twelve challenge pairs at the three opening layers, and
preserves the specified memory outside its working area. Both clean
builds reported only propext, Classical.choice and Quot.sound for
`SharedEntry.executed`, then passed the fixture and mutation checks.

The bit reader proves each opened row has a path in the log through
`BitBinding.Linked`, whose parent queries use the bit-level projection.
The whole-byte variant uses the existing graded `JointBinding.Linked`.
The two experiments are built in different directories. Only the latter
has the existing byte-based index and collision accounting available.
The bit branch still needs its index, charging proof and final witness
recovery. Neither experiment has a complete `CertificateR` yet.

### Graded shared machine

The whole-byte branch of `verify_shared.sh` now builds the extractor through
`Input.TrialFacts.run`. Lean checked the layer reads, decoding, carries and
machine execution. Kernel reduction gives 469,844 statements for the terminal
and 1,030,579 for the full program, leaving 17,997 below the cap. This
saves 1,390 statements versus the graded release. These checks cover the
machine component. The combined knowledge theorem still needs integration.

### Shared completeness and conditional security

The graded branch defines the complete submission with its unchanged
intermediate dispatch. Lean checked `SharedEntry.complete14`, `computes`,
`intermediate` and `certificate_of_rows`, including the shared header and
verification query bound. The last theorem still requires recovery of the
rows. The assignment proofs use seed indices 2/167/219, mixing indices
149/201/253 and fold indices 150/202/254. Lean also checked hidden counts,
joint seed and fold prices, assignment, and the graded exception bound.
Only propext, Classical.choice and Quot.sound appeared in the axiom reports.

### Draw and front history

The shared whole-byte generator specializes the draw planner to 198/250/272
and the late root lookup to 2/167/219. The final draw follows the 271
replayed entries and the tagged polynomial query. Lean checked the updated
ledger and mask law, scanner and assignment chain through
`SharedChain.first_weight`. That proof recovers the first weight from the
shared front using the seed buffer and the query at index 149. All reported
dependencies stayed within the three standard axioms.

### Shared knowledge theorem

Lean checked `Packed674.Columns14.SharedEntry.certified` for the whole-byte
shared entry. The shared grouping proof counts 117 draws, with each read
group aligned to eight bytes. The event proof uses the shared grid, shifted
root queries and fold histories. The coverage proof connects those events
to all three extracted rows and the authenticated 101-value tagged query.
The final theorem reports only propext, Classical.choice and Quot.sound.
The development check uses packaged dependencies on LEAN_PATH. Evaluation
of a standalone submission still requires the separate harness checks.

### Shared package

Use the graded build and packaging commands above with
`TERMINAL_DRAWS=15-12-9-shared`. The stage applies the same whole-byte
stopping policy followed by the shared front. Subtracting 1,344 bytes
from both the fixed cost and target leaves the continuation decision
unchanged. The native terminal source tree matched the signed development
run exactly. The assembler emitted the AVX-512 variant with the shared
wire marker. The packaging script selects the corresponding Lean reader
and theorem and excludes the superseded machine modules.

The local archive SHA-256 is
`289d39e4ae9753caa967545bd761ab29e9605882233b1ed74a984f4ec6818133`.
All 560 manifest entries passed and the source rule reported zero
findings in 552 Lean sources. All generated shared modules matched the
development checks after removal of the axiom reporting commands.

The standalone shared package from `7fa8e9e` passed `rf-cert final`
with status `ok`, no reasons and no provisional reasons. The local
build took 1,020.8 s, the comparator and default kernel replay 434.3 s,
Gate 77.8 s and badge compilation 103.5 s. Gate checked 89,901 constants
and reported only `propext`, `Classical.choice` and `Quot.sound`.
Its 18 duplicate normalized declaration diagnostics matched those from
the last passing graded package. The verifier SHA-256 is
`b0f5967192fba4d438c965dd3365cf43cbb12748229beb2a8790d6477f9445cc`.
The claim keeps error 2⁻¹²⁸, completeness error zero, 16,384 verifier
queries and fuel 2⁴⁸ + 8,192t. This staging result does not replace the
checked-in submission.

For step 15 on v4, the shared terminal can be linked with the six
checked-in recursive assembly files, without an external staging tree.
Place its generated `final.s` under `BUILD/asm-accelerated/`, then use
`REUSE_RECURSIVE=1 LINK_PREBUILT=1 TERMINAL_COLUMNS=14 TERMINAL_DRAWS=15-12-9-shared UNIFIED_CPU=v4 bash submissions/final/packed674/unified/terminal/package-native.sh BUILD MATRIX ENTRY`
with a fresh entry. Leave `GLIBC_STATIC_LIB` unset for the Nix shell's
Ubuntu compiler wrapper. A clean link produced a static 41,929,856-byte
binary and all seven assembly sources matched the certified package.

### Bit-level index

Apply `rs-guess/bit_index.patch` with `patch --fuzz=0 -p1` in a fresh
copy of the shared Lean staging directory. Add `BitGrade.lean` there and
build `BipartiteMerkle`, `BitGrade` and `BipartiteIndex` in that order.
These three modules passed targeted Lean checks. They adapt #1161's
bit masks to the existing query classes, retaining 229-byte leaf
queries and the prior whole-byte tags. The width table agrees with
the 1841/54 schedule at all 72 layer and depth indices, including
the default 248 bits beyond each shorter tree. The dynamic index
distinguishes the bit tags from the whole-byte tags when masking
the fourth digest word. The full machine and reader checks are separate.

### Shared compiled badge on the signed five-step fixture

With `LEAN_NUM_THREADS=1`, run `check_final.py` as above on each pinned
CPU with `--steps 5`. The 36,733-byte proof (163,467-byte file, 1,017
queries) was accepted in three fresh processes on each core. A fourth
process on each core rejected the two statement canaries and seven file
mutations. Startup includes the warm-up check.

| CPU | Verification runs (ms) | Median (ms) | Startup range (s) |
| --- | --- | --- | --- |
| 4 | 51.462, 49.320, 46.300 | 49.320 | 7.546–8.047 |
| 19 | 70.773, 70.306, 69.618 | 70.306 | 11.255–11.458 |

Both startups cleared 16 s. CPU 19 missed 64 ms by 6.306 ms. These
are local i5-14500 measurements on a different signed fixture from the
earlier graded checks. They do not isolate the effect of sharing rounds
and do not establish the 16-step target-machine result.

### Deferred AVX2 tree witness

The development feature `avx2-fill` makes P17 tree blocks available to
the same cooperative scheduler on this AVX2 host. Each worker reads
eight raw columns, transposes 512 rows, applies two 256-bit vectors per
position and writes the stored rounds of the packed extent. The default
feature set and AVX-512 round kernel are unchanged. The allocating
deferred API now explicitly requires retaining the stack and witness
until the workers have joined.

The release test `strike2a_zero_rmfe` passed all six cases with
`--features p17,avx2-fill` on x86-64-v3 with PCLMULQDQ and VPCLMULQDQ.
It compared the full stack and every word of all 24 layers against
eager generation for 4,096 blocks, checked deferred proof and transcript
equality, and exercised a 131,072-block tree. These correctness tests
provide no full-prover timing result.

### Reconstructing the accumulator value

`RecoverClaim.lean` evaluates the existing paired polynomial on the last
43 coordinates and combines the two outputs with the first coordinate.
It proves that the result passes the paired accumulator guard. After
building `SharedFixture` via `verify_shared.sh`, use the same Lean search
path for `lean -j1 -s131072 --run RecoverClaim.lean DIR` or replace
`DIR` by `--signed VK FILE STATEMENTS`.

The prototype removed packed header bytes 808 through 823 and rebuilt
them before verification. Both tests reproduced the original entire
proof and consumed the unchanged trace. The unsigned fixture went from
36,664 to 36,648 bytes (1,015 queries). The signed fixture went from
36,733 to 36,717 bytes (1,017 queries), with its signature verified.
These are experimental wire sizes only. A straightforward reader wrapper
runs the paired evaluator twice. The extractor prefix currently copies
102 raw header words starting at word 1, including both words of the
value. Adopting the omission needs a way to restore those two words on
the machine and a proof tying them to the transcript. The current
submission retains the field. The experiment adds no witness slots
or circuit constraints and does not hide the 44 coordinates.

### Reader and extractor integration for 1841/54

`python3 -B submissions/final/rs-guess/bit_stage.py SHARED_LEAN OUT`
generates the replacements for a freshly staged shared package. The
staged modules passed targeted Lean checks, including path recovery,
bit padding, mean and retroactive charging, and index semantics for
both tag families. The dynamic lookup has size 368 and cost 7,610,
down from 370 and 7,612. Lean checked a terminal size of 469,282,
a total body of 1,030,017 statements (18,559 spare), and the unchanged
fuel bound. These targeted checks used previously built dependencies.
A clean standalone build and kernel replay remain separate checks.

### Paired full P17 request timings

The current release circuit failed the maintained P17 source's region
check at startup. The benchmark uses its matching Compact43 circuit
from `da9a118` and verifies the assembly SHA-256 before building. All
four builds reported the same embedded circuit. Reproduce in the Nix
shell with `r=submissions/final/rs-guess`.

```sh
bash "$r/build_tree_bench.sh" .lake/paired-tree
taskset -c 0,2,4,6,8,10,12,13 python3 -Bu "$r/bench_tree.py" \
  .lake/paired-tree "$ORACLE" --steps 2 --pairs 4
```

Local i5-14500, AVX2 with VPCLMULQDQ, eight threads, one 2¹⁷-block
first request followed by one node request. Elapsed times sum the two
go-to-exit intervals. Each comparison alternated order over four pairs.
The common baseline uses AVX2 fill with neither scheduling option.
Each signed file was 697,583 bytes. The secure control and all 24 timed
streams matched both baseline files exactly. The service reported three
signatures, 75 replays, zero refusals and zero mismatches.

| Option | Baseline median (s) | Option median (s) | Median paired change (ms) |
| --- | ---: | ---: | ---: |
| Steal | 1.8082 | 1.8284 | +15.9 |
| Defer | 1.7113 | 1.7918 | +44.6 |
| Both | 1.7664 | 1.7787 | +19.5 |

None showed a median gain in this small sample. Both options stay off
by default. The results describe the standalone P17 source on this host.
They cannot predict the unified release's total time or AVX-512 behavior.

### Combined bit-packed package

`TERMINAL_COLUMNS=14 TERMINAL_DRAWS=15-12-9-bits` stages the
1841/54 policy and shared front together. The V4 Rust terminal sources
matched the tested bit fixture byte for byte. The static prover linked
at 41,925,760 bytes. The local archive SHA-256 is
`01c6916ff5d95bfc81a9687582ef556521f5516a84ec6dc3f98dbaed21b51406`.
The manifest matched and the source rule reported zero findings in
554 Lean files. The staged replacements matched the targeted check
sources and `Solution` imports the wire codec proof. The two 50,000-case
simulations with fixed cost reduced by 1,344 bytes yield mean selected
sizes of 36,543.37 and 36,543.14 bytes. The earlier unsigned bit fixture
was 36,695 bytes. These projections do not establish a scored size.

### Private accumulator witness prototype

On the signed J fixture used for the shared comparison, the existing
assignment reconstructs the claim from the preceding proof. The
prototype redirects each of its 90 matrix references from the public
input region to private words 245,799 through 245,888, removes the
90 words from the public vector and clears the old cells. It checks
that no matrix term previously addressed those private positions and
that every physical destination is live under the shortened projection.
There are 245,889 occupied words in this 249,856-word region, leaving
3,967. No extra page or polynomial coefficient is needed for placement.

The signed J signature, original assignment and all 1,988,475 terms of
the reduced matrix passed. Each of 90 individual one-bit changes caused
at least one row to fail. The private readback matched all 720 bytes of
the original claim. Lean's `same_terms` proves preservation of row terms
when the destination is fresh. `bound_claim` connects the private paired
evaluation check to `phiBothE` at the original public point under the
existing verifier guard. Both theorems use only the three standard
axioms. `CheckPrivate.lean` evaluated the 44 coordinates read back from
the witness and matched both limbs of the claim.

To reproduce, use the existing shared fixture dependency cache and signed
input, then check only the two new Lean modules against the shared cache.

```sh
bash "$r/private_acc.sh" "$fixture" "$signed_j" "$terminal" "$out" "$target"
cp "$r"/{PrivateAccumulator,CheckPrivate}.lean "$out/"
cd "$out"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -s131072 PrivateAccumulator.lean -o PrivateAccumulator.olean
lean -j1 -s131072 --run CheckPrivate.lean acc.bin
```

This is a witness experiment. The direct evaluator still reads the
private words locally. A succinct verifier needs a proof of that check
and a link to the committed cells before the field can be omitted from
the transmitted header. No 720-byte saving is counted.

### Comparing accumulator checks

`python3 -B submissions/final/rs-guess/acc_cost.py STREAM/setup` read
1,469,212 pure terms and 1,711,132 leaf terms in each of two cached
setups. The following figures are design costs. None is a measured
reduction in a certified proof.

* **Direct terminal evaluation.** A literal circuit for
  `Circuit::phi_q_legacy` multiplies one public coefficient and five
  private table values per entry. Counting coefficient scaling as
  linear leaves 12,721,376 variable field products before building
  equality tables or combining the selector. A translation with one
  constraint per product exceeds the entire 2²⁰-row gate domain.
  Factoring or sharing subexpressions would change that count.
* **Shared reduction.** The product of the multilinear equality
  polynomial at the private point and the public matrix polynomial
  is quadratic per variable. A separate 44-round check with two
  transmitted field elements per round costs 1,408 bytes, 688 more
  than the gross saving before endpoint checks. The current gate
  and wire phases use 20 and 21 rounds. Even a schedule reusing
  those 41 challenges needs three more rounds for this construction,
  or 96 bytes if sent separately. That estimate assumes compatibility.
  In particular the verifier must bind the hidden initial value and
  the equality product at the final random point to the committed
  limbs. Also the public matrix evaluation at the random endpoint
  remains. No soundness charge or size credit is assigned to this design.
* **Penultimate discharge.** The current intermediate prover already
  evaluates both circuits in `witness::build` and asserts their
  combination. In `typed::accumulate` the 45 line coefficients bind
  the old value at zero and fold to a fresh point. They are internal
  to the intermediate, so omitting those coefficients does not cut
  720 bytes from the terminal file. A local assertion cannot establish
  the new endpoint to the terminal verifier. A separate proof must
  be verified there or the same evaluation obligation returns.

Only the placement and direct local evaluation have passed the prototype
checks. Of these options the shared reduction merits further study if a
small committed endpoint check can be proved. The 16-byte reconstruction
remains independent. The baseline continues to send the full claim.

### Recursive cache audit for task 41

Both checked-in recursive tiers contain calls into `prove_inner4`,
including `prove_leaf4`. The maintained `prover-src` and the staged
terminal kernel lack that module. A scan of the available repository and
worktree Rust caches found 31 `lvm6_prover*.d` dependency files with
`prove6.rs` and none with `prove_inner4.rs`. The terminal fixture cache
contains the opening and front dependencies only. The recursive setup
expects separate pure and leaf circuits. Using the release circuit in
the standalone P17 binary stopped at the region check before ready.

The complete GitHub trees of the pinned submissions confirm the
source mismatch. [#674 at ce3abc6](https://github.com/Layr-Labs/recursion.fast/tree/ce3abc6515a8e818858b22dbd99c5a7c0316f843/submissions/final)
has only one Rust file, tools/placement/support.rs. The verifier
fixtures use its archived recursive assembly. The stream implementations
in [#1180](https://github.com/Layr-Labs/recursion.fast/blob/67c12419d708a15c5edf19133045d5d5c5612ca6/submissions/final/prover/prover/src/stream.rs#L410)
and [#1184](https://github.com/Layr-Labs/recursion.fast/blob/12607bf6e4084a4a923ff019cbc283637ad4081f/submissions/final/prover/prover/src/stream.rs)
call prove6::prove_leaf and prove6::prove6 respectively. The cached
stream sources matched the upstream Git blob IDs. Neither submission
contains a prove_inner4 source path.

The [accepted #1262 entry](https://github.com/Layr-Labs/recursion.fast/tree/4485a83950b06a5b6264be515239d23ee2c87750/submissions/final)
contains byte-identical copies of both checked-in recursive tiers.
Its v4 assembly still calls `prove_inner4::prove_leaf4` and
`prove_inner4::prove_pure4`. Its target run measures a single build.

The complete Git trees of #1255 through #1270, excluding #1262, contained
six entries without Rust sources under `submissions/` and nine with
`prove6.rs`. All nine `stream.rs` files use `prove6::prove6` or
`prove6::prove6_pending`. The latter appears in
[#1265](https://github.com/Layr-Labs/recursion.fast/blob/3436b40745b808daa1ed5416ea0ab9128fe378ac/submissions/final/prover/prover/src/stream.rs).
Among the original author's earlier entries, #370, #378, #385, #390,
#397, #401 and [#414](https://github.com/Layr-Labs/recursion.fast/blob/9bc1b0c009a4255664fe944b7bd1f31033bc8649/submissions/final/prover/prover/src/stream.rs)
also contain `prove6.rs`. #466 contains only one Rust file. None of
these trees has a `prove_inner4.rs` or `prove_inner4/` path.

Reusing the six assembly files preserves the released recursive prefix
for functional replay. It cannot measure a source change to that prefix.
Paired unified comparisons need matching source and an accelerated
incremental cache for the two-circuit prover. Until then the standalone
results remain specific to Compact43.

### Unified recursive call paths

The two pinned tiers have different tree witness implementations.
In [v4 Leaf4](../prover/prover-v4.s#L102955) one background worker
starts before `commit0_4`. After `commitment4`, the pool drains the
queue through `claim_all`, then the caller joins the worker before
`prove_tree_with_live` (lines 103230–103252). The worker and pool
callbacks use `run_until_done` with atomic block claims at lines
234465 and 234483. There is no intervening upper-witness join where
the Compact43 stealing patch helps. Moving the final join past the
initial transcript work remains a candidate for an accelerated build.
It must still precede the first dependent witness read.

The [v2 witness builder](../prover/prover-v2.s#L245034) clears both
queue counters. The local AVX2 adapter accelerates carry-less
multiplications and group folds but keeps this witness builder.
To check the actual path, run the following in the development shell
with a v3 terminal assembly, release oracle and a fresh output directory.
The optional diagnostic adds four calls to the local intermediate and
reports to stderr. Leave it off for measurements.

```bash
p=submissions/final/packed674
local_dir="$p/unified/terminal/compact_l0/local_avx2"
ps -eo pid,etime,rss,comm --sort=-rss | head
bash "$local_dir/link_local.sh" "$terminal" "$out" --trace-inner4
ps -eo pid,etime,rss,comm --sort=-rss | head
taskset -c 0,2,4,6,8,10,12,13 python3 -Bu "$p/integrated/replay.py" \
    "$out/prover" "$ORACLE" "$out/stream" --steps 3 --timeout 240 \
    --request-lock /tmp/rf674-native.lock --require-inner --seed compact-L0-ab
grep '^inner4 ' "$out/stream/"{timed,secure}-{1,2,3}.log
```

In the three-step diagnostic both modes produced identical signed files.
The service counted five signatures, five replays, zero refusals and
zero mismatches. Every leaf reported both counters zero at spawn and
at drain. Each node reached `prove_sponge_inner4` and then
`prove_unpacked_core`. Removing the diagnostic calls and their helper
bodies reproduced the previous AVX2 intermediate byte for byte.

The v4 node calls the same two routines at lines 105188 and 745887.
The [unified witness](../packed674/unified/witness/witness.rs#L169)
stores the 25 final Y lanes after three eight-round segments.
The [sponge](../packed674/unified/witness/sponge.rs#L152) uses 4,096
rows. Compact43's virtual Y and eight-wide position changes target a
different four-segment reduction. Timing either there cannot establish
a gain for the unified node. The empty local queue also prevents a
paired measurement of the v4 join on this host.

### Paired Compact43 final requests

The two-step experiment stops before Shape B. Step 16 calls both
`prove_four_core` and `virtual_y` in `prove_b.rs`. To measure each
change independently, the final benchmark starts with the maintained
P17 source at `d28e134`, restores just `four_checkpoint.rs` and the
sponge's `prove.rs` from `7059e2f`, then enables one change at a time.
Tree stealing and deferred joins stay off. All builds retain the existing
overlap of stack initialization with signing the final leaf.

Use a fresh output directory and set `ORACLE` to the release build
of `rf-oracle` in the Nix development shell.

```sh
r=submissions/final/rs-guess
bash "$r/build_tree_bench.sh" .lake/final-pairs final
taskset -c 0,2,4,6,8,10,12,13 python3 -Bu "$r/bench_tree.py" \
  .lake/final-pairs "$ORACLE" --steps 16 --pairs 4
```

Local i5-14500, eight threads, AVX2 and VPCLMULQDQ. Each pair used the
same inputs and oracle key. Order alternated between pairs. Times cover
go through exit. Deltas are medians of within-pair differences, with
negative values indicating a saving.

| Change | Scope | Base median (s) | Changed median (s) | Paired delta (ms) |
| --- | --- | ---: | ---: | ---: |
| Vectorized positions | 16 steps | 20.517 | 20.676 | +167.9 |
| Vectorized positions | Step 16 | 9.265 | 9.307 | +44.1 |
| Parallel virtual Y | 16 steps | 20.800 | 20.403 | −57.7 |
| Parallel virtual Y | Step 16 | 9.350 | 9.220 | −91.0 |

Vectorization won two of four streams. Parallel virtual Y won four of
four streams and three of four final requests. With one fixture and
four pairs, the latter is a tentative local gain. The secure control
and 16 timed comparison streams reproduced all 16 signed files each.
Compact43 signs an extra leaf at step 16, giving 32 signatures and
544 replays with zero mismatches or refusals. The final signed file
was 200,792 bytes. These kernels belong to Compact43's Shape B.
The single-digest terminal uses a different reduction and the unified
recursive tiers still lack matching Rust source.

### Original placement experiment for task 46

The [single-digest prototype](internal/README.md) supersedes this experiment.
The original prototype could change cell placement
without adding rows, but it does not supply a verifier check linking a
hidden evaluation to the opening. The private evaluation in
`bound_claim` is a hypothesis. Neither that theorem nor `same_terms`
proves a verifier with this check removed. Both targeted Lean checks
used only `propext`, `Classical.choice` and `Quot.sound`.

On CPU 4 the cached AVX2 and VPCLMULQDQ fixture ran two warm-up pairs
and 16 alternating pairs on the same witness. The measured region
includes stack placement and checking all 1,048,576 rows. Matrix
decoding, static redirection, assignment generation and negative controls
are outside both intervals. Public and private medians were 7.649 and
7.645 ms. The median paired private minus public difference was +0.027 ms.
All 1,988,475 terms remained in the same rows. Occupancy rose by 90 words
to 245,889. The local interpreted Lean evaluation with access to the
private words took 24.201 s including decoding and comparison. That
interpreter timing cannot estimate compiled badge latency.

The shared extractor reads proof words 13 through 102 into prefix words
15 through 104, as checked by `CheckSharedPrefix.accumulator_reads`.
On the signed bit fixture the prefix matched the original 720 bytes.
Deleting them produced a 35,443-byte string and changed the extractor
input. No end-to-end private proof was produced, so full private proving
and badge times are unavailable. The retained format has **zero net
bytes saved** and introduces no extra verifier work or soundness charge.

### Five-step bit-packed development replay

The five-step `compact-L0-ab` stream used the existing checkpoint and
an incrementally compiled shared terminal with the 1841/54 bit schedule.
All five files matched byte for byte. The service recorded nine signatures,
nine replays, zero refusals and zero mismatches. The secure run made
163,261,110 queries. The recursive CPU self-test selected the fallback
tier, so this is a functional run only. The final signed file was 161,480
bytes, SHA-256 `8c2d87e4abe97a41d2e88511fe3000814d476e5d6381bb6ea74bb758b1ba8f3e`.
It contained a 36,163-byte proof and 1,004 trace entries.

| Layer | Siblings | Original bytes | Graded bytes | Packed bytes | Padding bits |
| --- | ---: | ---: | ---: | ---: | ---: |
| L0 | 281 | 8580 | 8400 | 8330 | 7 |
| L1 | 205 | 6320 | 6177 | 6126 | 0 |
| L2 | 139 | 4294 | 4234 | 4195 | 3 |
| Total | 625 | 19194 | 18811 | 18651 | 10 |

Repricing the same siblings gives a saving of 543 bytes against the
original and 160 against the whole-byte grades. The other 17,512 bytes
are fixed. This is a single draw and does not change the simulated mean.

`python3 -B submissions/final/rs-guess/audit_paths.py --bits 1841 --shared
STREAM/proof-5.bin` reconstructed every sibling byte. Run
`CheckSharedPrefix.lean` and `CheckSharedDispatch.lean` against the cached
bit modules with `--signed STREAM/vk.hex STREAM/proof-5.bin STREAM/statements`.
Append the audit's padding offsets to the dispatch arguments, here
`26441 9511`. Lean verified the signature, matched 2,020 prefix words,
271 challenges and nine coefficients, and accepted the unmodified proof.
The dispatch rejected each high padding bit set separately, including the
spilled L2 byte, a changed embedded key, a truncated proof, an incomplete
trace and deletion of the 720-byte accumulator. The independent Python
audit also rejected both padding changes and a truncated header.

The cached Lean axiom check for `SharedEntry.certified` reported only
`propext`, `Classical.choice` and `Quot.sound`. Full package certification,
kernel replay and badge timings are still pending for this variant.

### Shared verifier profiles on both core types

The cached compiled shared whole-byte badge (SHA-256
`b0f5967192fba4d438c965dd3365cf43cbb12748229beb2a8790d6477f9445cc`)
accepted the 36,733-byte signed fixture once at startup and another
100 times per CPU. The sampling command above used CPUs 4 and 19
separately with `--raw`. For each sample the first matching stack frame
from the inside out determines one phase. Unrecognized frames remain
in the other bucket. Inlining and continuations limit this attribution.

| Repeated request phase | CPU 4 samples | CPU 19 samples |
| --- | ---: | ---: |
| Final projection | 2,891 | 3,810 |
| Shared front | 2,044 | 2,695 |
| Opening | 161 | 184 |
| Header and layout | 61 | 112 |
| Signature and trace | 26 | 31 |
| Replay prefix | 9 | 6 |
| Coefficient recovery | 8 | 13 |
| Other | 277 | 336 |
| Total | 5,477 | 7,187 |

Projection and front account for 90.1% and 90.5% respectively on
CPUs 4 and 19. Within the inclusive stacks, lane contractions appeared
in 1,321 and 1,767 samples and direct public matrix evaluation in 798
and 1,098. During startup through the first request the initializer
appeared in 8,869 of 9,302 and 10,953 of 11,456 samples respectively.
The phase totals were checked against both raw stack logs.

The earlier uninstrumented CPU 19 median of 70.306 ms needs a 6.306 ms
reduction just to reach 64 ms. This profile changes no verifier code
and gives no latency measurement for the bit-packed variant.

### Dependency-consistent bit reader check

The earlier targeted check imported some unchanged dependents from the
whole-byte build. Rechecking the affected import graph caught a stale
legacy terminal size in `UnifiedCertificate`. The two-instruction saving
at 281 lookups changes this size from 456,461 to 455,899. Commit
`7dbc1f3` updates the generated constant. The kernel recomputed the
equality, including the size of the legacy program used by its dependents.

`check_bit_cache.py WHOLE_TREE BIT_TREE OUTPUT LOADER LEAN` takes the two
Lake work trees with `submission` and `.lake/build` directories, a dedicated
development cache and the existing Lean command. Set `LEAN_PATH` to the
organizer libraries and Lean standard library. The bit tree must contain
the corrected generated sources. The check reused 262 bit artifacts and
11 unaffected whole-byte artifacts. It rebuilt 228 affected modules,
including the corrected legacy certificate. The `--check-only` pass found
501 cached modules and rebuilt zero. All nine axiom reports in
`CheckBitIntegration.lean` used only the standard axioms. The targets
cover the codec, opening reader, dispatch, extractor machine, program
size and fuel. They exclude the final security theorem and badge.

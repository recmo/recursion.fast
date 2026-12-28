# Single-digest terminal proof

This development variant changes the native terminal prover and Lean verifier.
The certified baseline is still packaged separately. The verifier takes the
contract statement and verification key, a final proof and oracle answers.
There is no child proof or accumulator argument. The contract still requires
the signature on the final trace.

## Where the public inputs went

The terminal matrix redirects 90 limbs of the outgoing claim and eight
words of the two child inputs to private stack words. The 44 field coordinates
are split into groups of 8, 8, 7, 7, 7 and 7. The six groups need 974
additional subset products. Each has one multiplication row, giving
5,844 new sparse terms. The witness occupies 247,845 of 249,856 live words.
Keccak row 2501 absorbs the node tag and the outputs of rows 2499 and 2500.
Its four output words enter the batched opening against the supplied digest.
The verification key enters through the existing public matrix inputs.

The extra sumcheck reduces the hidden claim to an evaluation of the two
public circuits at transcript challenges. It shares 23 rounds with the first
Keccak layer and 21 with the second. For each weighted coordinate the
equality factor is b(1+t)+(b+t)a and the zero factor is b(1+t).
Ordinary coordinates use 1+t+a and 1+t. Each weighted round contributes a
factor b(1+b) to the starting claim. The verifier rejects zero scales.
The two partial values and six group products cost 128 bytes. Three new
draws fit in the nonce area. Powers 1 through 11 of the last mixing
challenge bind the final claim, six groups and four output words.

## Local development fixtures

The reference is the signed five-step bit-packed run. Both prototypes use
the same signed recursive input. Each prototype produces an unsigned
terminal fixture with an oracle trace. Changing the transcript changes the
selected Merkle paths.

| Variant | Fixed bytes | Siblings | Total | Queries |
| --- | ---: | ---: | ---: | ---: |
| Shared bit-packed reference | 17,512 | 18,651 | 36,163 | 1,004 |
| Hidden accumulator, cf46740 | 16,920 | 18,940 | 35,860 | 1,016 |
| Single digest, 9390590 | 16,824 | 19,031 | 35,855 | 1,019 |
| Statement-seeded replay | 16,824 | 19,302 | 36,126 | 1,028 |

The fixed reduction is 720 + 96 − 128 = 688 bytes. The eight leading bytes
contain two format bytes and six nonce bytes. The 96 omitted bytes were the
leaf data root, previous statement and a redundant copy of the key.

Use `stage.py` with an existing staged bit fixture and a new destination,
then run `cached_fixture.sh` with the cached Rust target, staged main.rs and
driver path. Run `audit_paths.py DIRECTORY --internal --bits 1841` to check
physical siblings independently. Use the same incremental Lean dependencies
as `check_bit_cache.py` for PrivateVerifier, SharedFixture and CheckInternal.

AccumulatorAlgebra proves the coordinate and subset identities. A matching
trace checks interoperability on that input. PrivateSolution proves the
rendered CertificateR claim in the incremental Lean workspace. CheckPrivate prints the axioms
of the submission and certificate. Both use only propext, Classical.choice
and Quot.sound. The claim uses error 2⁻¹²⁸, completeness error zero,
16,384 verifier queries and fuel 2⁴⁸ + 8,192t. This development check
does not include a clean build, comparator, independent kernel replay,
Gate or compiled badge. The packaged baseline remains separate.

## Transcript and extractor

The extractor tape starts with four statement words and has no key argument.
The first Fiat–Shamir message after the domain query now consists of the
previous answer, 24 fixed protocol bytes and the 32-byte statement. The
verification key remains an input to the circuit. The independent verifier
matched all 1,028 queries of the new fixture. The Lean query bound applies
to arbitrary inputs and oracle functions. The parent binding theorem derives
the node hash from a sponge relation and the tagged, padded child bytes.
PrivateRecovery connects the batched opening to those premises.

Generate the private extractor modules with
`python3 extractor.py BIT_LEAN_DIR CACHE_DIR` and
`python3 binding.py BIT_LEAN_DIR CACHE_DIR`. The inputs are the pinned
bit-packed modules, the output directory is the incremental Lean workspace.
Include ColumnCoverage and ColumnLayers in the bit-packed dependency
cache. For the initial incremental build over those dependencies,
compile these modules in order. On subsequent edits rebuild only changed
modules and their importers.

```text
AccumulatorAlgebra EndpointBatch HiddenRows ParentBinding PrivateLate PrivateLayout TripleBlock
HiddenFamily HiddenWire ParentSponge PrivatePlans
HiddenPhi ParentSignature
HiddenLink Tensor
SubsetOrder TensorFamily
MaskProduct TripleInstances
BlockLayout HiddenGate
BlockRead HiddenMatrix
PrivateRows TensorSplit
PhysicalRows RowPermutation TensorDot
PhysicalBridge RowGuard
CheckRows CorrectionProof TensorStack
CheckedMatrix TensorValid
CheckMatrix PrivateVerifier TensorEndpoint
CheckInternal CheckTensor PrivatePrefix SingleDigest TripleTwin
HiddenGateTwin PrefixRead PrivateChain
HiddenMatrixTwin PrivatePipeline
HiddenJoined
HiddenComposition
TableSpec
StackSpec
StackGrid
RestoreView
PrivateWords
PrivateBatch PrivatePacket
ParentValue PrivateEmit
PrivateRounds
ParentBits
ParentPayload
ParentTower
PrivateFront
PrivateCapture
ExtraLinear PrivateFlow
ExtraPages
ExtraCombined
PrivateDefect
PrivateReads
ParentCoefficient
ParentLoop
ParentEvaluation
PrivateLoops
PrivateDigest
PrivateScale
PrivateEndpoint
PrivateMasks
PrivateCoords
PrivateGroup
PrivateSegments
PrivateAlignment
PrivateOpening
PrivateOpened
PrivateTrace
PrivateUnpack
PrivateSeed
PrivateAcceptance
PrivateAccepted
PrivateKey PrivateLoad
PrivateDispatch
CheckDispatchSmoke CheckReplay PrivateTape
PrivateStage
PrivateReplay PrivateView
PrivateHistory PrivatePath
PrivateLayer PrivateRoot PrivateRoute
PrivateCarry PrivateCutoff PrivateTerminal
PrivateRun PrivateUnified
PrivateExecuted PrivateFinish
PrivateBytes PrivateHidden PrivateOutsidePaths PrivateOutsideRows
CheckResources PrivateOutsideSupport PrivateOutsideUnique PrivatePulls
PrivateCandidates PrivateOutsideLog PrivateOutsideReplay PrivateOutsideRoot
PrivateFold PrivateOutsideFacts
PrivateOutside PrivateRoutes
PrivatePolicy
PrivateExceptions
PrivateTrail
PrivateFreeze PrivatePayload PrivateTests
PrivateFrontData PrivateHits
PrivateBind PrivateEvents PrivateStart
PrivateLater PrivateQuota PrivateSmall PrivateVisible
PrivateGood PrivatePost PrivateSwitch
PrivateCoverage PrivateRoots
PrivatePosted
PrivateRecovery
PrivateSubmission
PrivateSolution
CheckPrivate
```

The generated chain and pipeline specialize the original
declarations, so import them in place of SharedChain and SharedPipeline.

The kernel checked 466,350 terminal instructions and 1,027,085 total
program statements, leaving 21,491 below the cap. The machine satisfies
the existing fuel bound. PrefixRead proves the four statement reads and
all other prefix word sources. CheckReplay matched all 274 chain queries
and the polynomial tag on the statement-seeded fixture. CheckInternal
accepted it and rejected eight mutations, a wrong statement, a wrong key
and a shortened trace. These tests use Lean's interpreter. They provide no
compiled badge timing. The resource argument establishes the machine's
behavior within its fuel bound. PrivateSubmission supplies the semantic extraction proof.

## Signed five-step replay

A local run with seed `compact-L0-ab` and the statement-seeded terminal
produced a 35,879-byte proof. Its 16,824 fixed bytes and 19,055 path
bytes agree with the independent path audit. The three layers contributed
8,327, 6,097 and 4,631 path bytes. The signed file was 162,197 bytes.
Its SHA-256 was
`213e67fe70ca15fb6c704a34ca1d28bc40e5bbf7ac195a5eee729753c3331482`.

All five secure files matched the timed outputs byte for byte. The service
replayed all nine signatures with zero refusals and zero mismatches.
CheckReplay verified the final signature over 1,020 queries and reconstructed
all 274 extractor queries from the statement and proof. This run used a
fallback prefix and provides functional evidence only. It does not measure
the full 16-step competition stream.
CheckDispatchSmoke verified the signature and accepted the same 35,879
bytes through the submitted VTw.VwithS wrapper in the Lean interpreter.
CheckInternal accepted the signed proof and rejected all eight byte
mutations, a different digest, a different key and a shortened trace.

For the local five-step replay the final request took 25.564 seconds
in timed mode and 29.825 seconds in secure mode. These numbers include
the final recursive join and the single-digest terminal prover. The
five-step totals were 647.343 and 645.761 seconds with the fallback
prefix. No paired speed comparison follows from this fixture.

## Selection simulation

Run `python3 internal/holdout.py STAGED/src/terminal` from rs-guess.
Retraining on 100,000 samples with seed 401 moved the bonus threshold
to 35,814 bytes to preserve the same incentive after the fixed reduction.
The script matched all three packed decision tables byte for byte and
checked their indexing in the staged Rust source. Each independent holdout
used 50,000 samples with physical sibling sharing and bit rounding.

| Seed | First ticket mean bytes | Selected mean bytes | Below 36,500 |
| --- | ---: | ---: | ---: |
| 769071 | 36,342.62 | 35,855.37 | 99.786% |
| 2950122 | 36,342.53 | 35,855.14 | 99.766% |

All simulated selections were below 37,000 bytes. These estimates give
neither a size guarantee nor an official result.

HiddenFamily proves the degree bounds and weighted-to-ordinary transition.
HiddenPhi proves multilinear interpolation for the two public circuits,
the equivalence of the zero initial claim to the hidden evaluation, and
the weighted starting value of the second phase. TripleTwin connects the
executable block and coordinate change to their verifier specifications.

HiddenLink proves the scaled carry between the two phases and the exact
partition of their 23 and 21 coordinates into six groups. It derives the
second endpoint from the group-product equations and the last linear
equation. StackSpec and PrivateOpened relate these equations to the
physical stack and opening.

Compile SubsetOrder and MaskProduct after HiddenLink. The coefficient
and product lists use the lowest bit for the first coordinate. The proof
covers all masks through width eight. Given the singleton cells and the
multiplication constraints for each nonsingleton mask, their dot product
is exactly the group evaluation. The empty mask contributes one.

BlockLayout and BlockRead follow MaskProduct. The kernel evaluated the
actual verifier table. It found all 44 singleton addresses at the prescribed
offsets and exactly 974 other pairs in order from 245889 through 247836.
BlockRead uses those addresses to derive the group result from the stack
inputs and multiplication rows. StackSpec links these rows to the matrix.

SingleDigest proves the exact public interface of the packed header.
For any proof with the eight-byte prefix, unpacking inserts precisely
the runner's digest, 32 zero bytes and the verification key. Stripping
these 96 bytes returns the original proof. The only public statement
is the 32-byte digest supplied by the runner. The contract authenticates
the final oracle trace under a separately supplied verification key.
Compile SingleDigest before CheckResources.

TripleInstances specializes the shared three-family specification to
the first 15+5 and second 15+6 rounds. Both use the deployed Keccak
families, and the second accepts an arbitrary list of matrix entries.
The first hidden family has three ordinary rounds left after the gate
claim is removed. Compile this module after TripleBlock and HiddenLink.

HiddenGate follows TripleInstances. Its stage specification removes the
gate contribution after five ordinary rounds, then the hidden contribution
after three further rounds, before finishing the last Keccak round. The
result carries the 23-coordinate partial evaluation into the wire stage.

HiddenMatrix follows HiddenGate. The wire stage keeps the witness point,
changes the matrix coordinates, checks the carry and removes both terms
before the last three Keccak rounds. Its specification assumes bounded
matrix rows and leaves the initial wire identity and final group binding
for the surrounding proof.

HiddenGateTwin and HiddenMatrixTwin relate the executable stage outputs
to these specifications. HiddenMatrixTwin assumes MatrixCorrect for the
supplied matrix evaluator.
HiddenJoined then relates all executable rounds to their composed verifier
program. It checks that Link contains the first 23 challenges followed by
the 21 wire challenges, the original weights of both stages, the final
value and the six groups. It retains the same matrix hypothesis.

Compile HiddenRows before TripleInstances. Its three arbitrary column
tables allow additional multiplication rows beyond the original program.
The stage specifications use the nonzero guards to exclude degenerate
scales when passing their starting claims to the caller.

HiddenComposition combines the two stages with the initial and final
Keccak checks. Its specification includes the hidden equality F(a) = y
for any multilinear F and any 44-coordinate witness. The resulting
obligations are the sponge claims, wire opening and hidden endpoint.
This requires a proof of the wire identity linking the raw columns to
the augmented matrix. It is a component of the security argument.

HiddenWire proves the wire identity for every bounded sparse entry list
and recovers the original restored columns on the unmodified matrix.
TableSpec applies it to HiddenComposition. The next step is to identify
the physical evaluator with a bounded list and derive the intended
constraints from its three columns.

PrivateRows, PhysicalRows and PhysicalBridge define the sparse matrix
with redirected inputs and six entries per product. The kernel checked
the 974 physical rows and all their address bounds. For a base matrix
below row 524288, vanishing of the augmented gate table implies both
the original wiring on restored private inputs and the multiplication
relations required by every group. The verifier checks the base row bound at startup using the same
entry representation as the compact cache.

RowPermutation and RowGuard check the compiled entry list against the
abstract base matrix. CheckRows found 2,196,029 entries below row 524288.
The 294 affected entries combine into 98 nonzero terms because outputs
2 and 3 share a batch weight. CorrectionProof uses the entire filtered
list, including cancellations. CheckedMatrix proves that the compact
cache plus these corrections and the 974 new rows computes the augmented
matrix. Its four lookup tables split the 41 challenges into 10+10+10+11.

## Soundness on arbitrary stack values

The sumchecks must handle stacks whose subset products are inconsistent.
TensorStack interprets the committed cells as six linear functionals.
TensorEndpoint reduces their contribution to six openings and one scalar
opening without assuming the multiplication constraints. TensorValid uses
the multiplication rows to recover evaluation at the original 44 coordinates
once the augmented wiring holds.

StackSpec combines these arguments with TableSpec and the checked base
row bound. It derives the original wiring on redirected columns and the
private accumulator equality from the reduced claims. The checked_rounds
theorem connects the executable rounds to this reduction. Its hypotheses
are the startup checks on the live layout and compiled entries.
PrivateRecovery and PrivateFinish supply the opening and extraction links.

StackGrid proves that the six groups cover the 44 private coordinates in
order. It specializes the reduction to the deployed pair of circuits and
the compact stack. RestoreView proves the effect of every redirected
address and recovers the original matrix and wiring given the reconstructed
header and its accumulator. PrivateWords proves that the two private
digests and 45 pairs of field words reconstruct that header exactly,
including the unchanged verification key and the trailing zero padding.

The checked evaluator accepted the signed 35,879-byte fixture with 1,020
queries under the Lean interpreter. It rejected eight proof mutations, a
different statement, a different key and a shortened trace. These checks
provide no compiled badge timing.

ParentSponge defines the extra input at row 2501, where the previous
sponge used a zero message. It proves the tag, byte shifts and padding
for all 136 bytes and derives the node digest from rows 2499 and 2500.
StackGrid uses this column in both the premise and the reduced claims.
ParentSignature proves that rows 0 through 2500 still supply the trace
digest and all signature inputs. The opening must enforce the modified
column and the digest at row 2501.

PrivatePacket recovers the eight checked cell equalities linking the
signed packet to rows 2499 and 2500. It proves signature validity and
packet replay from the restored wiring, the modified sponge and the
accumulator relation. PrivateEmit proves that the existing machine
finish stage produces a witness of the contract relation when the
decoded polynomial satisfies the private grid and its row 2501 digest
matches the statement. PrivateRecovery derives the hypotheses under the log conditions.

PrivateBatch instantiates the degree-11 batching bound with the actual
wire defect, accumulator endpoint, six group openings and four statement
words. Its mixSpec theorem retains the two sponge claims and bit-plane
evaluation across the draw. PrivateOpened connects the projection and five halvings.

StackGrid carries the statement equality through both shared rounds.
ParentValue isolates the changed bottom claim at index 2501 and proves
that all other bottom rows and the entire top claim are unchanged.
PrivateRounds proves the quadratic draw for the modified bottom claim,
the top claim and the bit planes while retaining the degree-11 opening
defect. It charges the existing two-bit grinding budget.

ParentBits and ParentPayload prove that the changed bottom claim is
the sum of the six fixed bits at positions 1, 2, 3, 6, 520 and 1087
and the 512 bits of the two child digests, with the point weight for
row 2501. ParentTower expresses the latter as 32 Frobenius terms on
the 16 physical limbs of those digests. The proof uses the low-subfield
invariant of the extracted stack. It covers the full input row and
the unused capacity bits.

PrivateFront composes the shared reductions, the two mixing draws,
the five Frobenius halvings and the final scale. Its postcondition is
the single remaining opening equation on the recovered stack, with the
shape bounds needed to interpret it. PrivateCapture proves that the
executable capture replays this program and returns its particular
compact result and extra terms. ExtraCombined proves the projected opening equation.

PrivateFlow checks the executable schedule of 120 draws and the 120-byte
initial cursor offset. Given the fixed log tests, a clean log and the
projected opening implication, privateFinish recovers both the grid
predicate and the statement equality. PrivateEvents assigns the tests to the global schedule.

ExtraLinear represents the extra word pairs and raw limbs as a linear
functional on the 21-bit stack. Its multilinear claim has exactly the
defect of that functional on the stack restricted to the cube. ExtraPages
proves that the executable projection of these terms equals the 14-column
projection of this claim for 12 challenges and at least 97 coefficients.
Reads outside the cube vanish because each routed array has 8192 pages.


ExtraCombined proves that the exact Boolean check in afterSeed implies
the 14-column opening equation for one multilinear claim. Its target is
the sum passed to trialOpening14. Its defect on every stack is the sum
of the compact and extra defects.

PrivateDefect isolates the constant scalar from the degree-11 batch
and identifies the decoded compact claim with the original weighted
slices and that scalar. Its captured_holds theorem supplies the opening
implication used by privateFinish under one remaining identity, Reduced.
This identity equates the verifier's generated linear terms minus their
target to the parent input contribution plus coefficients 1 through 11.

PrivateReads proves that the linear claim reads each private pair from
the same physical words as the matrix, including the outgoing scalar
at offset 88. Appending the two raw limbs of each of the four output
words changes the linear evaluation by its scaled row-2501 value.

ParentCoefficient proves that the 64 bit weights for each lane inside
the extracted 512-bit child payload give the required tower coefficient.
ParentLoop connects the nested loops in parentTerms to the 32 conjugates
on each of the 16 limbs. ParentEvaluation sums these coefficients on the
physical stack. Its parent_eval theorem proves the parent input portion
of Reduced for arbitrary stack contents.

PrivateLoops rewrites the actual reduce program as folds over the
coordinate, group and digest updates. PrivateScale proves that the six
groups end at the seventh power of the batching challenge. PrivateDigest
checks the four remaining powers against the supplied statement and
the parent's four output words. With scale_seven, reduced_of_groups
leaves the group and endpoint identity for coefficients 1 through 7.

PrivateEndpoint uses the verifier's flagB guard to identify the paired
matrix evaluation with the pure and leaf selector polynomial at the
hidden endpoint. The starting target agrees with the product of the
six group evaluations. The opening_holds theorem now requires the two
GroupEquations for the executable group loop, covering the correction
factor and the sum of the six weighted group differences.

PrivateMasks checks the bounds of every pair in the real address tables.
The mask_dot theorem accounts for the constant mask in the target and
all other masks in the appended private terms. It requires the coefficient
array to have the same size as the address table. The identity holds on
arbitrary stacks, even when the claimed subset products are inconsistent.

PrivateCoords proves by induction that the executable coefficient array
has exactly the mask-table length and order, and that each coordinate
multiplies the correction by the required factor. PrivateGroup combines
this with mask_dot for one block at any aligned offset. The proof uses
the verifier's split between weighted and ordinary coordinates.

PrivateSegments proves the weighted sum and the correction factor across
a sequence of consecutive blocks. PrivateAlignment checks both actual
offset lists and the change in weight indexing at coordinate 23.
PrivateOpening composes all six groups and discharges GroupEquations,
Reduced and the captured opening implication. PrivateOpened uses this
result in the 120-draw flow theorem. Given an opening on the recovered
stack, the verifier guards, a clean log and the required fixed sample
tests, it proves the private grid predicate and the parent digest equality.


PrivateUnpack identifies the extractor tag in the short proof with the
token in the restored proof. PrivateSeed recovers the first two logged
queries and establishes the chain anchor. PrivateAcceptance and
PrivateAccepted connect a successful verifier run to the front guards,
the captured claim, its projection equation and the three opening traces.
PrivateLoad derives the three draw receipts and, on a clean log, the
tagged polynomial load including all 101 coefficients.

PrivateKey proves that the logged 56-byte prefix and the external key
reconstruct the checked 120-byte header, including the zero digest.
PrivateDispatch routes terminal proofs through a layout check and the
private verifier. Other tags keep the existing dispatch. The layout check
compares 1,949 replay words with the decoded proof, masking the unused
key bytes, then checks three root slices and both early high blocks.
The forward reader is proved equal to the extractor's slot specification.
CheckReplay passed this layout check on the 35,879-byte signed fixture.
The query bound holds for the full dispatch.

PrivateTape proves word-for-word equality of the live part of the machine
tape and the forward reader, including the four words copied from the
statement. PrivateStage bounds every query span by 15,592 bytes. The
remaining machine words can have arbitrary values. Under the machine
input bounds, a clean log and the captured challenge history, stage_sem
proves that the scanner installs the four challenge pairs for each of
the three layers and preserves unrelated memory.

PrivateReplay converts an opening trace to an execution with the three
fold and authentication records. PrivatePath, PrivateLayer, PrivateCarry
and PrivateRun connect the recovered row conditions to the decoded stack
in machine memory. PrivateFinish proves the terminal program emits the
signed child witness for the private dispatch on inputs in the machine
domain. PrivateRecovery supplies its Recovered hypothesis.

PrivateView and PrivateHistory account for the 56-byte transcript header,
the masked header suffix, the seed and the front. PrivateRoute checks
the opening starts at query indices 153, 205 and 257. PrivateExecuted
derives a single execution from the verifier and the layout guard on a
clean log. PrivateBytes proves accepted_inputs for that execution, tying
all twelve challenge pairs to the three roots, both early high blocks
and the tagged terminal polynomial. This discharges the challenge
history in TrialFacts.

## Bit-packed root search

PrivateRoot uses the verifier's bit widths, leaf positions and query
headers for all three root lookups. The root tag is 128. The inherited
whole-byte lookup used 240. A signed verifier replay alone cannot check
which lookup the extractor executes. TrialRoot.search proves the lookup
against the logged query, and PrivateCutoff identifies the prefix ending
at that root. PrivateTerminal uses this code in the measured program
size and the fuel proof. The private dispatch also checks the contract
machine input bound of 8 × outCap proof bytes before unpacking.

## Recovery from the private transcript

The first mixing query follows 152 transcript entries. The three
seed indices are 2, 170 and 222. The event assignment and retroactive
charges use those same positions. TrialRootIn.classify reads the layer
index from the bit-packed query header. PrivateQuota proves the combined
probability law for each verification key with the 1841/54 split.

PrivateRecovery proves PrivateEntry.rows. Given acceptance on a clean,
bounded log outside the charged events, it derives all three decoded
messages, the private grid constraints and the parent digest equality.
The first message supplies the stack used by PrivateFinish. This proof
uses the combined MLE of the original front and the private accumulator.

## Extraction on oversized logs

The contract bounds the machine tape for Computes, while knowledge
soundness also covers logs outside that domain. PrivateOutside constructs
a shorter log in original order from the polynomial token, replay answers,
root and domain queries, authentication paths and a final bounded query.
PrivateSmall proves each root has a later bounded query. On clean logs
the filter retains at most 2^32 entries of at most 2^20 bytes and preserves
the row recovery facts. The same terminal machine can therefore decode a
witness on the shorter input. Neither branch needs the verification key
as an extractor input. PrivateOutsideUnique independently proves that
the recovered first message is unique.

## Final request search budget

The 1600/295 selector uses 26 windows shared across the three opening layers.
Each window contains 1,048,576 trials. The initial search always runs until
the first valid ticket at each layer. The selector counts those tickets,
the preceding transcript probes and all completed windows when deciding
whether to spend another window. Only optional search has a hard bound.
The decision uses logical nonce counts so both oracle modes choose the
same proof regardless of elapsed time or service batch sizes.

Use `stage.py FIXTURE NEW_DIRECTORY --split 1600` with NumPy and SciPy
available. The default 1841/54 mode needs neither package. The 1600 mode
first verifies the existing 1841/54 tables and Rust indexing, then changes
the widths, retrains the three policies and checks the packed tables
against the new indices. Run `holdout.py NEW_DIRECTORY/src/terminal --split 1600`
to repeat the simulation. The bonus threshold remains 35,814 bytes and
the work price remains six bytes per window.

The following paired simulations use 50,000 samples per seed, the same
mandatory draws and the actual per-layer bit rounding. Trial counts
include mandatory probes in the opening model. They exclude tree hashes
and do not predict a wall-clock deadline.

| Seed | Windows | Mean proof bytes | Mean trials, millions | 99th percentile, millions | Over 40 million |
|---|---:|---:|---:|---:|---:|
| 769071 | 48 | 35,828.08 | 43.33 | 61.60 | 69.178% |
| 769071 | 12 | 36,162.33 | 17.57 | 34.55 | 0.278% |
| 769071 | 26 | 35,988.57 | 28.11 | 44.30 | 2.684% |
| 2950122 | 48 | 35,829.45 | 43.37 | 61.75 | 69.220% |
| 2950122 | 12 | 36,159.72 | 17.59 | 35.10 | 0.288% |
| 2950122 | 26 | 35,988.40 | 28.12 | 44.53 | 2.796% |

The 26-window mean is 35,988.48 bytes. Of the 100,000 simulated
proofs, 51,114 were below 36,000 bytes. Compared with 12 windows,
this saves 172.54 bytes for about 10.53 million more trials on average.
The optional work cap is 27,262,976 trials. Mandatory searches can take
the total above that cap.

Two incremental AVX2 comparisons used the same signed intermediate
and a fresh service key per comparison. Each policy produced identical
proof and trace bytes with local hashing and service hashing, including
a reverse-order repeat through the service. In the first comparison
both policies used 36,348 bytes. In the second the proof shrank from
36,340 to 36,122 bytes. These terminal-only fixtures exclude the
intermediate prover and final signing.

An earlier incremental AVX2 test used the same signed intermediate and oracle
for both selectors. The terminal prover took 13.089 s with 48 windows
and 12.450 s with 12 windows using the local oracle key. Through the
service, alternating the order gave 18.201 and 18.232 s with 48 windows
and 15.790 and 16.081 s with 12. Proof sizes were 35,912 and 36,368
bytes respectively. Within each policy the complete unsigned terminal
proof and query trace matched across modes. These timings exclude the
intermediate prover, signing and process startup.

## Historical 1600/295 selector trial

The following split comparison used 48 windows for both schedules.

| Bank and retroactive charge | Seed | First ticket, bytes | Selected, bytes | Mean trials |
| --- | ---: | ---: | ---: | ---: |
| 1841/54 | 769071 | 36342.62 | 35855.37 | 43991520 |
| 1600/295 | 769071 | 36314.12 | 35828.08 | 43330477 |
| 1841/54 | 2950122 | 36342.53 | 35855.14 | 43979639 |
| 1600/295 | 2950122 | 36314.03 | 35829.45 | 43366914 |

The two 50,000-sample holdouts average 28.50 bytes saved on first
tickets and 26.49 after selection. On the existing 35,879-byte signed
fixture, the same sibling positions cost 8,300, 6,093 and 4,632 bytes
under the new widths. That would save 30 bytes. Changing the tree
changes the transcript, so this calculation only compares identical
paths. It predicts neither the new fixture's size nor a timing result.

## Native staging

With the existing packed release in `PACKED674_STAGE`, set
`TERMINAL_COLUMNS=14` and choose `TERMINAL_DRAWS=15-12-9-private-1841`
or `TERMINAL_DRAWS=15-12-9-private-1600`. Run
`bash submissions/final/packed674/unified/terminal/build-final.sh OUT MATRIX --stage-only`
in the Nix shell to generate Rust sources without invoking Cargo. OUT
should be a new directory. Its bit-reference subdirectory preserves the
input for comparisons. For both splits all Rust sources and embedded
binary data matched the local signed driver sources. The staging script
also copies a lengths.txt fixture used by tests. The default wire formats
remain available. No release assembly was regenerated for this check.

## Lean source packaging

Use `python3 -B internal/package.py NEW_LEAN_DIR --split 1841` from
rs-guess. The script stages the shared bit-packed sources, checks the
pinned inputs to the two private generators and writes the dependencies
reachable from PrivateSolution. It names that module Solution. Pass
`--packed BIT_LEAN_DIR` to reuse a staged source directory. The old
legacy terminal size expression is rejected. The corrected definition
has 455,899 instructions.

The 1841/54 package has 649 Lean files and 24,485,528 bytes. Its sources
matched the incremental workspace, including the rendered claim.
The repository source rule reported zero findings. Regeneration from
the maintained sources produced identical files. These checks cover
source staging only. The development entry has no new release assembly,
official badge timing or official competition result.

## 1600/295 signed replay

The same five leaves with seed `compact-L0-ab` gave the same statement.
The service used fresh keys. The local timed output contained 36,103
proof bytes and 1,028 trace entries. The signed file was 163,293 bytes
with SHA-256
`f03323e9a32008d6b83daf512d2fa2bbba432f162bb4ce42c0ce02a19ac10212`.
The secure replay reproduced all five files and all nine signatures
with zero mismatches or refusals over 193,821,482 secure queries.

| Layer | Siblings | 1841/54 on these paths | Actual 1600/295 | Padding bits |
| --- | ---: | ---: | ---: | ---: |
| 0 | 284 | 8420 | 8395 | 5 |
| 1 | 208 | 6221 | 6217 | 0 |
| 2 | 154 | 4666 | 4667 | 2 |

The independent path audit recovered all 19,279 sibling bytes and
16,824 fixed bytes. It found unused high bits at offsets 25818 and 8823.
On the new paths the split saved 28 bytes. The new trace had eight
more siblings and the proof was 224 bytes larger than the previous
signed example. With fresh keys and different paths, one sample cannot
establish an expected saving.

The final timed and secure requests took 25.398 and 29.558 seconds.
The five-step totals were 619.413 and 611.484 seconds. The recursive
self-test selected v4p on this host. These timings document a functional
run only. They are unsuitable for comparing accelerated implementations
or estimating the competition result.

Use `--split 1600` for the other schedule. The six changed modules
are BitGrade, TrialReader, JointBinding, JointPrice, SharedLate and
PrivateLate. The per-layer floors are 229, 230 and 232 bits. The middle
layer needs its own 230-bit floor for the retroactive ticket inequality.
Lean checked both charging inequalities and the scheduled widths.
The 1600/295 source scan also returned zero findings across 649 files.
For incremental development, `split.py BIT_LEAN_DIR GENERATED_DIR OVERLAY`
writes the affected sources and a topological order in OVERLAY/order.
Use a dedicated overlay first on LEAN_PATH with the 1841 cache behind it.
The two terminal wire markers select their corresponding Lean packages
in packed674/unified/package.sh.

The incremental 1600/295 overlay passed all 138 affected modules,
including PrivateSolution and CheckPrivate. All eleven axiom reports
listed only propext, Classical.choice and Quot.sound. All 649 packaged
sources matched the checked sources. The staged Solution.lean passed
a separate check against the same incremental imports.

Run CheckReplay and CheckDispatchSmoke with the overlay first on
LEAN_PATH and the same signed inputs. For this fixture the arguments
to CheckDispatchSmoke were `--signed vk.hex proof-5.bin statements 25818 8823`.
Use the high-bit offsets from audit_paths.py for each new proof.
CheckReplay verified the signature and matched all 274 extractor
queries. The interpreted submission wrapper accepted 36,103 bytes and
1,028 trace entries. It rejected a changed statement, a changed key,
a shortened trace, empty and truncated proofs, a trailing byte, eight
byte mutations and two noncanonical padding edits. These tests give
no compiled startup or latency measurement.

## Incremental native timing cache

A second development cache in the rs-width-13-14 worktree contains
ordinary per-module Lean objects. From rs-guess run
`python3 -B internal/dispatch_cache.py SRC TREE CACHE OUT` with the
staged 1600/295 Lean directory, the old column build's work/tree,
its opt/ab directory and a fresh scratch path. The audited copy lives
under .lake/rs14, with TREE at
`release.qkbNKH5R/logs/cert/run.i3vELgM9/work/tree` and CACHE at `opt/ab`.

The planner follows SpeedDispatch imports. It pins 189 unchanged
source files together with their Lean and native objects. Changing
LvmSchedule in a test invalidated 95 entries including its dependents.
OUT/recheck orders 387 changed modules and dependents. It includes
PackedBundle0323, whose archived object came from an instrumented C
file. This object cannot be reused. In the development copy only, the
planner marks PackedTable.keys explicitly noncomputable. This keeps
its Lean definition and proofs while avoiding enumeration of a large
proof-only set during module initialization. The timing executable has
different startup behavior from Gate's reachable-code build.

Two more development-only annotations make the driver usable with
a normal 8 MiB stack. Explicitly marking the two local Fintype Word
instances noncomputable avoids enumerating 2^64 words. The compiler
had also generated an eager copy of the specification matrix for
baseEntries. Its recursive tplInsts call overflowed the stack. The
timing copy marks baseEntries noncomputable and retains the actual
checkedData initializer, rowGuard and matrix corrections. All four
definitions keep their original values. No annotation is applied to
the staged challenge. No generated C or assembly is edited.

For the local build, put OUT/lean first on LEAN_PATH, followed by
TREE/.lake/build/lib/lean and the cached organizer dependencies.
For each module in OUT/recheck, run `lean -j2 -s131072 M.lean -o M.olean -c M.c`
in OUT/lean and compile the C with the cached column experiment's
`leanc -O3 -c M.c -o ../obj/M.o` flags. Compile TimeDispatch.lean the
same way. Use the same Lean 4.36.0 Yukon toolchain for all steps. Link
TimeDispatch.o, the CACHE/obj/M.c.o files from OUT/reuse and the
OUT/obj/M.o files from OUT/recheck with clang and @CACHE/link.rsp.
The response file references the existing organizer objects.

TimeDispatch uses the published RFBadge.main with the private dispatch
and the existing column submission's unused fields. In the original
1600/295 incremental theorem workspace, compile TimeDispatch.lean
against the SpeedDispatch imports, then check
CheckTimeDispatch.lean against PrivateSolution. The proof identifies
the query bound and verifier by definitional equality, then proves
equality of accF and RFBadge.check on all inputs. Its axiom report
contains only propext, Classical.choice and Quot.sound. This establishes
the check performed by the driver. Compiler inlining, code layout,
initialization and memory use can differ from the final badge.

## Local single-digest verifier measurements

The development executable's SHA-256 was
`a39a58edb9d11467fb902d006ce3a2378d016fc6f4ec96b758f3a0d066494cf5`.
Run the local `packed674/unified/check_final.py` function
`check_badge(executable, oracle, stream, loader, 5, False, 16384)`
with CPU affinity set before the call. It recalculates all five
statements, checks the file format and uses the organizer warm-up.
The table reports actual local times without the historical ratio.

| CPU | Three verification times (ms) | Median (ms) | Startup through warm-up (s), including negative batch |
| --- | --- | ---: | --- |
| 4 | 109.269287, 103.021184, 105.658971 | 105.658971 | 10.098, 10.046, 10.029, 9.688 |
| 19 | 149.305735, 150.040214, 150.269851 | 150.040214 | 15.247, 15.026, 15.125, 15.323 |

All six fresh processes accepted the signed 36,103-byte proof.
Both negative batches rejected a changed statement, a child statement,
a modified opening, signature, authentication path or oracle answer,
a truncated file, a trailing byte and an oversized length. Both medians
exceeded 64 ms. CPU 19 had only 0.677 seconds of startup margin in the
slowest process. The comparison to the limit is diagnostic. Gate and
the official runner must determine compliance before cutover.

### Sampled costs

In a separate run, `badge_sample.py LOADER DRIVER STREAM --steps 5 --count 100 --raw`
accepted one initial and 100 repeated requests on each CPU. The sampler
used a 1 ms CPU timer. Startup through first acceptance had 8,111 and
12,619 samples, with 508 and 730 in checkedData respectively. The
table partitions only the repeated requests by nearest recognized
stack frame. Inlining and continuation boundaries limit attribution.

| Phase | CPU 4 | CPU 19 |
| --- | ---: | ---: |
| Projection | 7,616 | 10,845 |
| Front excluding matrix | 1,410 | 2,139 |
| Matrix | 1,129 | 1,713 |
| Opening | 124 | 181 |
| Signature and trace | 18 | 37 |
| Layout | 13 | 10 |
| Replay prefix | 11 | 14 |
| Coefficient recovery | 9 | 20 |
| Other | 300 | 410 |
| Total | 10,630 | 15,369 |

The two projection functions account for most samples. On CPU 19,
cachedProject appeared in 4,209 stacks and Internal.project in 6,636.
Of those 6,636 stacks, 5,592 included routedPages. On CPU 4, the
corresponding counts were 2,819, 4,797 and 4,061. The private projection
builds 8,192 routed entries in each of four passes, separately from
cachedProject. These counts locate a source of repeated work. They
do not establish the speedup from sharing it. Replaying the classifier
on the two previous whole-byte profiles preserved both phase tables.

### Standalone verification of the signed final file

With the cached development executable and the five-step stream,
run this from the Nix shell. Set LOADER to the dynamic loader for
the cached binary, DRIVER to the timing executable and STREAM to the
fixture directory. The last 32 bytes of statements give the single
public digest. No previous proof, accumulator file or oracle key is
passed to the verifier.

```sh
stmt=$(tail -c 32 "$STREAM/statements" | od -An -v -tx1 | tr -d ' \n')
LEAN_NUM_THREADS=1 taskset -c 4 "$LOADER" "$DRIVER" \
    "$(cat "$STREAM/vk.hex")" "$stmt" "$STREAM/proof-5.bin"
```

A separate run on the file and driver identified above returned
`accept 107022996` (107.023 ms). This one-shot check is separate from
the warmed three-run medians.

### Factoring the projection

The development verifier uses the tensor weights from
[Succinct Multi-Linear Extensions](https://xn--2-umb.com/25/succint-mle/).
SpeedFaces contracts the low four-limb pattern at 127 offsets once
per twist and handles page carries separately. SpeedBank shares the
plane kernel and scalar conjugates. SpeedLanes3 checks the low-digit
identity before contracting adjacent tiles, reducing a five-product
gather to three. Each specialization has a Lean equality proof for
all inputs. The 1600/295 incremental theorem and timing checks passed.

From the repository root, run
`python3 -B submissions/final/rs-guess/internal/projection_ranks.py submissions/final/lean/ColumnTiles.lean`.
This separate analysis script constructs binary matrix branching programs
for the routing relation and tests all 2^22 Boolean inputs by bitset
evaluation. It uses exact elimination and subset dynamic programming.
Among orders pairing corresponding source and destination digits the
minimum peak rank is 9. The resulting 11 matrices of four-way choices
have 98 nonzero entries across all choices in this basis. Neither
quantity measures the work for the whole verifier.

After contracting the four lane weights and the 97 coefficients, each
cut rank is bounded by the routing rank times the smaller number of
distinct coefficient indices on either side, also capped by the two
source dimensions. The script prints those upper bounds. They omit the
source claims, the carry paths, and the final combination of conjugates.
The bitset evaluator is diagnostic only. It does not evaluate arbitrary
extension-field inputs.

At cf1064e the signed 36,103-byte fixture gave 46.03, 45.02 and
104.34 ms on CPU 4 and 71.64, 71.08 and 70.83 ms on CPU 19.
Startup through warm-up ranged from 10.35 to 10.65 s and 15.62 to
15.80 s respectively. Both runs rejected nine mutations. In 50
repeated CPU 19 checks, projection accounted for 1,814 of 3,713
samples. Within projection, 1,320 stacks included runCarryTables,
84 included routedProducts and 40 included a twist symbol. These are
inclusive sample counts from the incremental driver. The official
badge has not been measured for this revision.

### Joint lane and conjugate contraction

Revision `b1101db` retains the signed proof and transcript. It contracts
the following smaller matrices separately, allowing each one to use
its own order and to share work across conjugates.

* `SpeedStride` checks a factorization of the 25 by 17 continuation
  matrix. The first page is independent. The next sixteen pages come
  in four groups whose normalized weights are shared. Five columns
  therefore suffice for all 32 input rows. A failed identity uses the
  previous evaluation, including on malformed inputs.
* `SpeedLanes4` packs three prepared factors into one record per lane.
  The two weight records depend on parity and are shared across lanes.
  All three products accumulate before reduction. Two- and three-bit
  equality kernels use the binary field identity directly.
* `SpeedRows` uses a dual-column linear combination that follows a
  geometric progression on the last 60 coordinates. The progression
  is checked by Lean. The second column, four exceptional terms and
  a shift recurrence recover the dense row for each conjugate.
* `SpeedTwist` evaluates the additive 32-square map with 16 byte
  lookups. `SpeedScalar` shares three aligned wire windows over the
  four twists. `SpeedCarry` and `SpeedReuse` share endpoint tables and
  avoid reconstructing them when reading each padding word.

The incremental 1600/295 checks of `CheckPrivate` and
`CheckTimeDispatch` printed only propext, Classical.choice and
Quot.sound for the certificate and signed-check equivalence.
The staged tree passed the source rule with 665 modules. Each of the
16 Speed modules matched the source in both incremental builds.

#### Compiler settings and local comparison

The older development driver used `-O3` alone. The evaluator's badge
compilation in `harness/evaluate.py` uses `leanc -c -O3 -DNDEBUG`.
For a closer local comparison, recompile the following cached C files
with those flags into a separate object directory and substitute those
objects in the development link described above. Keep the remaining
cached objects. The two reused modules LvmSchedule and ColumnTiles
use TREE/.lake/build/ir. No Lean certificate checks change.

```text
All Speed modules
BipartiteMerkle ColumnProjection ColumnTiles Lvm6PhiStrF Lvm6TowerBridge
Lvm6VM2K Lvm6VPhi2L Lvm6VPhiDiag Lvm6VPhiE8 Lvm6VPhiRK LvmSchedule
PackedBundle0301 PrivateVerifier SparseBank SparseDiagonal SparsePack022
SparsePack023 SparsePhi TrialReader UnifiedDotDirect
```

Disassembly of the unrolled tripleDot for the default x86-64 target
showed 288 scalar integer multiplies. No packed multiplication was
emitted. The harness flags removed the compiler's runtime assertion
paths. No CPU-specific flags, intrinsics or generated C edits were used.

The same signed 36,103-byte proof on CPU 19 gave the following
within-process timings, nine consecutive requests per version.
The baseline link uses the earlier SpeedProjection and the same hot
object settings. These measurements isolate the source comparison
from the change in compiler flags. They are exploratory and unpaired.

| Projection | Median ms | Range ms |
|---|---:|---:|
| Before joint changes | 64.517 | 63.475–65.058 |
| Lane, row and carry changes | 61.374 | 59.609–78.907 |
| With byte-table Frobenius | 60.840 | 59.146–60.933 |
| With aligned wire windows | 59.925 | 58.398–60.201 |
| With endpoint reuse | 58.643 | 58.079–60.994 |

A separate CPU 19 profile collected 3,579 samples across 60 repeated
checks after startup and the first check. The sampler assigns each
stack to its nearest recognized phase.

| Phase | Samples | Share |
|---|---:|---:|
| Projection | 1,624 | 45.4% |
| Front excluding matrix | 1,070 | 29.9% |
| Matrix | 549 | 15.3% |
| Opening | 97 | 2.7% |
| Signature and trace | 21 | 0.6% |
| Header and layout | 11 | 0.3% |
| Replay prefix | 8 | 0.2% |
| Coefficient recovery | 2 | 0.1% |
| Other | 197 | 5.5% |

The final incremental timing executable had SHA-256
`bd34c925355b75effd730e0681803e1e67e77bfcb2fff0a29035a990053dbf21`.
The original signed fixture had SHA-256
`f03323e9a32008d6b83daf512d2fa2bbba432f162bb4ce42c0ce02a19ac10212`.
The following local checks use separate processes and include parsing.
Startup through warm-up includes the fourth process for mutation tests.

| CPU | Three checks in ms | Median ms | Startup through warm-up in s |
|---|---|---:|---|
| 19 | 57.664, 56.786, 56.834 | 56.834 | 13.092–13.589 |
| 4 | 35.727, 38.967, 36.534 | 36.534 | 8.222–8.959 |

All six signed checks passed. Both cores rejected all nine mutations.
The development script also prints a historical multiplier projection
of 94.345 ms for CPU 19 and 60.647 ms for CPU 4. These projections
are separate from the local measurements and do not establish target
hardware latency. The official Gate build, final badge and full stream
remain pending. No baseline cutover has taken place.

### Single transcript-dependent projection experiment (0b6c35d)

The development executable in `MBPTime.lean` evaluates one branching
program for the entire projection. It uses the same signed file as the
incremental checks above. The production dispatch and package are unchanged.

Run `python3 -B mbp_order.py` from this directory. The script reads the
Lean tile routing and searches all subsets of the 14 opening axes. It
allows the coefficient matrix at any position and minimizes peak width,
then the sum of widths, then the size of the central matrix. Within each
side, the dynamic program chooses the last axis by minimizing the cost
of the preceding subset. Width grows monotonically towards the matrix.

| From each end toward the matrix | Widths |
|---|---|
| Lane bits 1, 2, 3, 0 then polynomial band | 2, 4, 7, 14, 1352 |
| Row bits 0 through 7 then lambda power | 2, 4, 8, 16, 32, 64, 128, 256, 1024 |

The optimum is exact for this model with an independent coefficient
for every live entry. It gives upper bounds for correlated transcripts.
It does not establish a minimum for arbitrary factorizations of those
transcripts. In particular, even a dense matrix of this shape has
ordinary matrix rank at most 1024. The width 1352 counts addresses
between the left selectors and the transcript core.

`MBP.build` is independent of every opening axis. The logical matrix
has 1,384,448 entries. For tile t, row q and conjugate k, each entry
sums the four inverse-twisted limb weights against the normalized dual
basis and applies the common scale. The implementation moves the twist
through the dot product, shares the 512-word state factors across lanes,
uses one outer product for the 704 moved wire tiles and stores irregular
contributions separately. Lambda powers are fused into the multiply.
The earlier fully expanded version took 3,110 ms locally and the version
with just state and input factoring took 566 ms (three checks per process,
medians rounded). These figures describe intermediate experiments.

For the comparison, compile only MBPLanes, MBPWire, MBPProjection,
MBPDispatch and MBPTime in that order against the incremental verifier
cache. Link those objects in place of TimeDispatch, retaining the release
objects for the other modules. The experimental executable had SHA-256
`8e04abdf227ca3502c03b1cf1f790e0fa0ee5c4cccf8d230da50944c7fb6460b`.
Run with `--compare --serve` for the differential check. It passed for
one signed transcript, including the original opening, eight Boolean
corners with single-band polynomials and eight dense perturbations.
This is empirical evidence only. No equivalence theorem or security
certificate was added for this experiment.

For timing, use `--serve` with a single Lean thread on CPU 19. Take the
first signed check per fresh process after startup, in pair order
experimental/current, current/experimental, experimental/current.
All measurements include file parsing and matrix construction where
applicable. These are local incremental measurements.

| Implementation | First checks in ms | Median ms |
|---|---|---:|
| Current (98fdb5d) | 56.810, 57.003, 56.834 | 56.834 |
| Single matrix (0b6c35d) | 328.062, 324.614, 324.421 | 324.614 |

All six checks accepted. The single matrix took 5.71 times as long.
Even after factoring, the input scatter alone evaluates 25 × 2501 × 2
inner products of length 32 before applying the opening point. The
current verifier can contract opening variables earlier. Keep the
current verifier for the submission.

### Compiling the symbolic projection to a factored evaluator

The matrix above describes the coefficients of one polynomial. Its
two address sets need never coexist in memory. The implementation in
`LoweredProjection.lean` specializes the contraction by hand for the
14-column layout. It has no dependency on the dense MBP experiment.

* Compile the public routing permutation to operand indices once.
  Per twist, form the 64 lane/top products, cache repeated page ranges
  and compute individual remaining page weights on demand.
* Contract the row coordinates inside the existing endpoint and carry
  kernels. Keep paired state tiles in their three-term representation.
  The private link shares the same page lookup with the other terms.
* For each aligned wire interval, write the page index as 4j+d.
  The wire kernel splits into a high factor at j and a two-bit factor
  at d. The routed page splits into a tile coefficient at j and a top
  weight at d. The four-entry dot product of the low factors is common
  to every tile, so compute it once per twist. The three long windows
  have 544, 160 and 68 tiles, down from 2176, 640 and 272 pages. Keep
  unaligned cells, short points and the transcript remainder exact.
* Keep the high tables across the four twists. Passing the tables
  through a separate function matters in native Lean. Sampling showed
  that an earlier closure rebuilt both tables inside every high lookup.
  Inspecting the generated C confirmed both calls moved outside the loop.

`collapse` (in the namespace
`Packed674.Columns14.Internal.Lowered`) proves the aligned-window
identity. `evaluate_eq` proves equality to `together` on all
inputs. The timing executable uses `LoweredDispatch` and `LoweredTime`
in place of `SpeedDispatch` and `TimeDispatch`. The latter two remain
available for comparison. The check module is excluded from timing.

The CPU 19 development comparison uses the cached release objects
and identical signed fixture described above. Only the five new
executable modules were compiled. The new executable has SHA-256
`435cfd196bc61c7735dce48c5366417275807e2d4e428fa6e13bfe5e850a4216`.
The nine-check single-process medians were 56.813 ms for the compiled
contraction and 58.103 ms for the current verifier.

Fresh processes on the same core used one warm-up followed by one
signed check. Pairs alternated new/current, current/new, new/current.

| Incremental executable | Three signed checks in ms | Median ms | Startup through warm-up in s |
|---|---|---:|---|
| Current | 57.163, 56.720, 57.024 | 57.024 | 14.348–14.935 |
| Compiled contraction | 55.782, 55.457, 56.015 | 55.782 | 14.486–14.947 |

The fourth new process started through warm-up in 15.121 s and rejected
all nine canaries and mutations (two statements, opening, signature,
authentication path, truncation, trailing byte, length and oracle answer).
There is limited local startup margin. These are development results
only. The clean build, comparator, replay, Gate and official badge are
pending for this version.

`CheckLowered.lean` proves both `timing_check_eq` for the whole badge
check and `loweredCertified` for the private submission with only its
verifier replaced. Both checked incrementally with only propext,
Classical.choice and Quot.sound. The staged submission remains unchanged.

## Clean single-digest certificate and compiled badge

At `170c24e` the private challenge uses the factored projection through
`SpeedDispatch`. The timing comparison above describes the earlier
incremental drivers. `UnifiedInstance` shares the live rows between
matrix validation and the private correction table. Both checks still run.
The private proof format and extractor are unchanged.

Run `python3 -B submissions/final/rs-guess/internal/package.py --split 1600 DEST`
with the packaging dependencies available. Use a new directory for DEST
and stage it as the entry's Lean directory alongside the existing claim.
The local certificate used fresh submission artifacts and the cached
organizer dependencies. It covered the Lean entry only.

The first clean attempt exhausted memory in ExtraLinear. Two general
lemmas now keep the 2^21-term weight and the folded group state abstract
during rewriting. Splitting SharedCore from the layout reader lets the
shared reductions build independently of the extractor layout.
Packaging combines single-import proof chains in scoped sections.
The final package has 636 Lean modules, down from 656 on the failed run.
There is no successful pre-change clean timing for this candidate.

| Local phase | Seconds | Limit in seconds |
|---|---:|---:|
| Lean build | 1027.3 | 1200 |
| Comparator and Lean kernel replay | 448.6 | 600 |
| Gate | 74.0 | 120 |
| Badge compilation | 98.2 | 180 |

The evaluator returned `ok` with no provisional reasons. The comparator
and Gate used the same 1,274 artifacts. Gate reported only propext,
Classical.choice and Quot.sound. It also emitted the same 18 duplicate
normalized declaration name diagnostics for PSigma.casesOn._arg_pusher
as the preceding certified build and returned PASS. The optional second
kernel was omitted.

The certificate covers knowledge error 2^-128 per query at logCap 2^120,
zero completeness error, qV 16,384 and fuel 2^48 + 8192 t.
PrivateTerminal proves the extractor size is 1,027,085 statements
against the 1,048,576 cap. The badge SHA-256 is
`40fe953b76dce431a478b1a87d1931b92b9a56e9a94919f6e2ef51478a7cb1f8`.

Regenerating all 636 files without the packed source cache reproduced the
certified sources byte for byte. Local timing used `check_final.py` with
`--steps 5`, the Yukon loader, one pinned core and one Lean thread.
Each batch used three fresh processes for the signed checks and a
fourth for rejection tests. Startup includes the warm-up response.
The five-step fixture has a 36,103-byte proof and 1,028 queries in a
163,293-byte signed file with SHA-256
`f03323e9a32008d6b83daf512d2fa2bbba432f162bb4ce42c0ce02a19ac10212`.

| CPU and batch | Startup range in s | Signed checks in ms | Median in ms |
|---|---:|---|---:|
| 19 first | 12.577–13.051 | 66.641, 106.390, 104.848 | 104.848 |
| 4 | 8.056–8.385 | 39.610, 40.585, 39.259 | 39.610 |
| 19 second | 12.903–13.163 | 61.023, 61.799, 61.241 | 61.241 |
| 19 third | 12.761–13.172 | 61.016, 61.971, 62.638 | 61.971 |

Every batch accepted all three signed checks and rejected the two
statement canaries and seven mutations. Startup stayed below 16 seconds.
The first CPU 19 batch exceeded 64 ms and the two repeats had only
2–3 ms of median margin. The cause of the first batch's slowdown
remains unresolved.

An additional diagnostic on CPU 19 alternated three pairs of fresh
Gate and development processes in AB, BA, AB order. Each process
received a warm-up and ten signed checks. Median latency within each
process was 59.839, 59.795 and 59.747 ms for Gate and 57.182, 57.032
and 57.131 ms for the incremental driver. These repeated checks do
not replace first-check measurements. In a separate 45-check sample,
front verification including matrix evaluation accounted for 48.8%
of samples and the factored projection for 42.1%.

Task 35 covers local certification and measurement. The baseline stays
in place pending a complete 16-step timed and secure run on the target
machine. These results are local and no entry was submitted.

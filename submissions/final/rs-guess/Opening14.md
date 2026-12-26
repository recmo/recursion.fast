# Shortened terminal opening

The development drivers default to 14 columns. Pass 11 as the final
argument for the current submission profile. The scored assembly and
`Solution.lean` still use 11 columns.

| Quantity | Current | Shortened |
| --- | ---: | ---: |
| L0 field elements per leaf | 11 | 14 |
| L0, L1, L2 low lengths | 32768, 2048, 128 | 24832, 1552, 97 |
| Draws | 17, 11, 9 | 16, 11, 9 |
| L0 ticket threshold | 267698353477 | 267764471396 |
| Terminal elements including guard | 132 | 101 |
| Logical bytes before paths, including front | 20320 | 19568 |
| Bytes reused for siblings | 1480 | 632 |
| Fixed serialized bytes | 18840 | 18936 |

The shortened prover uses 16 lanes for folding and Merkle leaves of
224 bytes. It passes the exact low lengths through folding, claim
transfer and opened-row evaluation. Only the CRT input vectors are
extended to the transform sizes. Both the stack and public weights
are zeroed outside the 18 blocks in [ColumnTiles.lean](../lean/ColumnTiles.lean).

The two leading suffixes hold 32 and 16 bytes of packed nonces. Exchanging
a 22-bit fold nonce with the 37-bit L1 query nonce places the end of the
13th field at exactly 256 bits. Every field fits in one suffix. The
extractor can therefore use the existing bounded slot reader, including
the original special case for front slot 164. The proof in
[ColumnWire.lean](../lean/ColumnWire.lean) covers 2236 words, ending
66 field elements into the terminal polynomial.

## Comparison

Run these commands from the worktree root in the Nix development shell.
Choose fresh paths under `.lake`. The terminal test needs the prepared
packed release, the packed terminal matrix and the signed intermediate J
from the [development driver](../packed674/unified/Development.md).

```sh
r=submissions/final/rs-guess
python3 -B "$r/opening_cost.py"
bash "$r/run_opening.sh" .lake/short-open
bash "$r/run_opening.sh" .lake/current-open 11
export PACKED674_STAGE=/path/to/packed-release
bash "$r/run_terminal.sh" .lake/short-term "$matrix" "$packet"
bash "$r/run_terminal.sh" .lake/current-term "$matrix" "$packet" 11
python3 -B "$r/compare_terminal.py" .lake/short-term .lake/current-term \
  "$matrix" "$packet" .lake/paired --pairs 6
```

The drivers use the v4 target when the required extensions are present
and AVX2 with PCLMULQDQ otherwise. On the AVX2 path the CRT uses
VPCLMULQDQ when available. Otherwise it computes each product in
two 128-bit halves and keeps the four-lane transform. Both profiles use eight workers.
`UNIFIED_CPU=v3` forces the AVX2 build. The isolated opening uses a
synthetic claim and a deterministic local oracle. The paired test checks
the compiler flags, alternates run order and uses the same oracle key
for both layouts in each pair. The timings cover the terminal process. The terminal test
constructs the witness from J, checks the reduced matrix, proves the
front and opening, and records the ordered queries for replay.

Under independent uniform draws, a node at depth d is sent when it
receives no draw and its sibling receives at least one. With m draws,
the probability is (1 − 2⁻ᵈ)ᵐ − (1 − 2¹⁻ᵈ)ᵐ. Summing with the actual
29-, 30- and 31-byte widths gives 9367.436 and 8861.134 expected L0
sibling bytes. The expected total saving is 410.302 bytes after adding
the 96-byte fixed cost. Lower layers have the same draw distribution.
Nonce search and paths both vary across runs.

### Local AVX2 measurements

Six pairs used the same signed intermediate, eight workers, and deterministic
oracle keys 0 through 5. The host supports VPCLMULQDQ. Each pair alternated
which layout ran first. The times include process startup, matrix and packet
checks, proof generation, trace replay and file output. A Lean interpreter
was active during the measurements.

| Key index | 11 bytes | 14 bytes | 11 seconds | 14 seconds |
| --- | ---: | ---: | ---: | ---: |
| 0 | 39254 | 39174 | 12.186 | 15.322 |
| 1 | 39254 | 38678 | 12.157 | 13.771 |
| 2 | 39471 | 39079 | 12.119 | 13.216 |
| 3 | 39346 | 38956 | 14.477 | 11.215 |
| 4 | 39811 | 38768 | 10.893 | 12.253 |
| 5 | 39565 | 39016 | 11.872 | 14.555 |
| Mean | 39450.2 | 38945.2 | 12.284 | 13.389 |

Search and opening averaged 1.775 s for 11 columns and 2.303 s for 14.
The remaining time increased by 0.576 s. If both layouts have a common
prefix of T seconds, the mean paired difference in time times bytes
(14 minus 11) is 37025.8 − 505 T. This crosses zero at 73.32 s.
The local measurements do not establish an official score or a verifier
time on Zen 4.

## Lean replay

```sh
export RS_BASE="$(realpath ../../.lake/lean-audit/out)"
export RS_LAKE_ROOT="$(realpath ../..)"
bash "$r/verify_opening.sh" .lake/short-term --full
```

The script rebuilds the list bound, placement and opening proofs. It
audits the key theorems and compares the native and Lean wire formats.
The differential test uses the native projected value and target as
reference data. The optional `--full` argument to `CheckColumnReader.lean`
also computes the public projection from the compact front.

Set `RS_MERKLE14=1` to also build the staged Merkle index and check that
the 229-byte first-layer queries match the reader. The scored 11-column
index still uses 181-byte queries.

## Certificate status

Run `python3 -B "$r/verify_certificate.py"` from the worktree root to
stage a 224-byte L0 leaf and a 14-column `Solution.lean`. The script
compiles every submission module in a fresh directory, then audits the
axioms of `RecursionFast.Challenge.certified`. Set `RS_LAKE_ROOT` to an
organiser checkout with built dependencies. The build uses two concurrent
Lean processes by default. Override this with `JOBS`.

`ColumnCertificate.lean` proves `certificate_at_width`. The staged
solution discharges the payload size equality by computation. Both the
probability law and the recovery proof use `Transcript.route.events`.
The original submission still uses 11 columns pending the release checks.

The first layer uses a list threshold of 100,068 and a degree bound of
24,837. The draw must leave at least 100,089 agreeing positions. The
extra 21 cover up to 15 duplicate coordinates and the six agreements
needed by the four fold rounds. The next layers retain their original
thresholds. `Input.visibility_loss` bounds the probability of exceeding
the hidden-coordinate allowances across all three layers by 3 / 2^528.

`Accepted.receipt` exposes the seed, compact front, three opening traces
and public equation. `Policy.Posted.recover` proves that a layer with
the specified history, equations and row coverage has a single selected
message satisfying the public claim and the decoder's error bound.
`Input.Facts.run` connects all three layers to the machine before witness
emission. `recovered_of_rows` uses one domain completion for all three.

`Receipt.executed` recovers the actual transcript prefixes.
`DrawHistory.coverage` binds each opening to the logged root, and
`Start.rows` works from the terminal polynomial back through the
middle and first layers to the compact circuit witness. The verifier
checks the machine prefix with `Extractor.replayPrefix`. Together these
lemmas discharge the decoder argument for every verification key.

The AVX2 fixtures exercise 325 Fiat–Shamir queries and 2,236 recovered
words each. A full Lean interpreter replay also checked the public
projection on one fixture. Release checks additionally require kernel
replay, extractor limits, compiled verifier timing and a deterministic
signed stream.

## Certified baseline

The staged entry passed local `rf-cert final` with no provisional reasons.
The build took 923.5 s, the comparator 520.1 s, the gate 72.5 s and the
badge 101.9 s. These are certificate timings on the development host.
The declared error is 2⁻¹²⁸, completeness error is zero, and the query
limit is 16,384. The extractor resource proof uses the unchanged fuel
budget. The staged v4 assembly has SHA-256
`3c9d0e66d03185cd4c6e85b8c5ad0f948f3ee64c75982ebc20e211d58bd314ca`.

Build the candidate terminal with `TERMINAL_COLUMNS=14 FINAL_ASM=accelerated
UNIFIED_CPU=v4` and the existing `terminal/build-final.sh` recipe. For a
local signed replay use the same column setting with the standalone
driver and the flags selected by `terminal/cpu.sh`.

## Shortened three-layer search

The exact certified 14-column baseline is commit `204e639`. Its local
certificate passed with 520.1 seconds of comparator time. The changes
below are experiments and do not change the scored parameters.

The candidate search uses the trial coefficients in [#1128](https://github.com/Layr-Labs/recursion.fast/pull/1128)
and the pricing constraints in [#1131](https://github.com/Layr-Labs/recursion.fast/pull/1131).
From this directory, with SciPy available and the pinned Git object
`4b7ec16e9be0b6dc705023800aac6b3ccdc8a71c` available locally, run

```sh
git fetch --no-tags https://github.com/Layr-Labs/recursion.fast.git refs/pull/1128/head
python3 -B -m unittest test_joint
python3 -B layer_search.py 0 15204352 112000 77 /tmp/short0.json
python3 -B layer_search.py 1 3801088 8100 77 /tmp/short1.json
python3 -B layer_search.py 2 2752512 750 76 /tmp/short2.json
python3 -B joint.py /tmp/short{0,1,2}.json
```

The fitter recomputes the trial charges at dimensions 24838, 1556 and
101. A floating-point linear program suggests weights. Each accepted
interval must pass an integer check. The optimizer uses the exact
40-bit position masses, counts shared siblings once and keeps the
29/30/31-byte label schedules. It searches nearby integer probe prices,
then allocates 256 and 128 bits separately in the two row suffixes.
The frontier minimizes expected bytes, leaves, mean trials and variance.
Leaves approximate commitment work. Trial variance estimates replay
risk under independent fresh answers. Neither predicts a wall-clock limit.

| Model | Draws | Mean bytes | Leaves | Mean trials | Trial standard deviation |
| --- | --- | ---: | ---: | ---: | ---: |
| Certified layout | 16/11/9 | 39043.91 | 19922944 | 106.560 M | 73.870 M |
| Shortened candidate | 15/12/9 | 39027.33 | 21757952 | 11.427 M | 6.335 M |
| Larger domains | 15/12/9 | 39098.23 | 22675456 | 9.581 M | 5.380 M |

The larger variant uses (15728640,115000,76) and (3145728,820,76)
at the first and last layers. Both forecasts exclude optional sibling
search and coefficient recovery.

Generate the three Lean modules in a scratch directory with
`python3 -B joint_cert.py /tmp/short0.json /tmp/ShortLayer0.lean`
and repeat for layers 1 and 2. Compile the generated modules first,
then compile `TrialReader.lean` and `JointPrice.lean` with that directory and the checked
14-column modules on `LEAN_PATH`. The generator keeps the domain types
and word enumeration identical across the three proofs. This prevents
Lean from reducing large finite sets during type comparison.

The joint bound charges 37, 43 and 31 bands. The repeated-point events
cost another 11, 1 and 1 units respectively. On the uniform product
space the combined exception probability is at most 124 × 2⁻²⁶⁴.
The first domain exceeds 2²³, so its repeat charge uses the full
counting inequality. The file also checks the probe reserves, 40-bit draw
bounds, short-label inequalities and ticket reserves. The `reader_prices`, `reader_width` and
`reader_draw_bound` theorems check the executable parameters against
these bounds. The end-to-end proof below applies these bounds to the adaptive log.

## Bounded sibling search experiment

Run `python3 -B stopping.py` in this directory with NumPy. This uses the
15/12/9 candidate above, trains on 100,000 samples per tree, and evaluates
two separate paired 50,000-stream holdouts. The continuation table uses
16-byte bins for prefix and incumbent, a 48-window optional horizon, and
1,048,576 nonces per window. It charges six bytes per window and rewards
finishing below 38,500 bytes with a 400-byte bonus. Those are model
weights, pending calibration against native execution. The mandatory
search is always completed, so the horizon is not a bound on total work.
Future mandatory costs are rounded down to complete windows in training.

| Holdout seed | First bytes | Selected bytes | Selected mean trials | Selected p95 trials |
| --- | ---: | ---: | ---: | ---: |
| 769071 | 39028.41 | 38540.84 | 44.17 M | 55.69 M |
| 2950122 | 39027.63 | 38538.25 | 44.08 M | 55.83 M |

These simulations assume independent fresh tickets and include no
coefficient savings. They do not measure service time. For a development
build, pass `--stage /absolute/path/to/fresh/driver/src/terminal` to
`stopping.py` after staging the 14-column Rust driver. This modifies the
staged driver and its private fs6 transcript source. Use a second fresh
copy with `--first` for the control. Rebuild each driver with matching CPU
flags. The deployment checks are listed below.
The selector consumes the selected nonce plus one for mandatory searches,
independent of how many answers the local or service batch fetched.
It reuses the service adapter and compares the exact serialized paths in
nonce order, retaining the earlier ticket on ties.

## Recovery and timing checks

The baseline five-step development replay produced a 38,613-byte proof
with 1,074 queries. The secure run replayed all nine signatures with
zero refusals and mismatches. The badge accepted three times and rejected
the changed statement, first-child statement and changed opening. Its
local median of 1,896.809 ms exceeds the 64 ms limit. The scored switch
remains blocked. Sampling the accepted verification placed 2,021 of 2,187
samples inside `stateGather`. The follow-up caches the page and equality
tables in a record before entering the lane loop.

A second full certificate with this cache and the kernel optimizations
passed locally. The build took 899.4 s, the comparator 483.5 s, the gate
77.5 s and the badge 100.8 s. The same signed proof passed all three
checks and all three mutations were rejected. The local verifier times
were 154.326, 147.839 and 150.374 ms. Subsequent changes cache the
2,048 tile routes and factor the four limb weights out of each 20-term
state dot product. The shortened layout preserves these groups even
where the older 128-page periodicity fails.

The first factored version passed the certificate but regressed to
330.449 ms because the generated code recreated the weights for each
lane. Returning the two endpoint closures as a pair restored sharing.
The full staged certificate with this fix passed with no provisional
reasons. Build, comparator, gate and badge took 883.9, 481.4, 73.2 and
106.2 seconds respectively. All three checks accepted the same signed
proof and all three mutations were rejected. The pinned development
times were 82.589, 82.612 and 80.257 ms. The median remains above 64 ms.
All of these certificate and badge measurements use the 16/11/9 profile.

`Recover9.lean` checks the nine final samples against the reconstructed
polynomial. It rejects a zero pivot. The trial verifier runs the opening argument on the recovered polynomial. The tag is the answer to
the 1,648-byte message consisting of the previous digest and all 101
coefficients. The 325-answer fixture in `CheckRecover9.lean` reconstructs
the original proof from both the nine equations and the tagged log entry.
On the AVX2 fixture the two recovered proofs matched the original 39,077
bytes after transmission of 38,965 bytes. This test uses the certified
16/11/9 layout. Run it against a complete native fixture with
`lean --run CheckRecover9.lean DIR` after compiling `Recover9.lean` and `TrialReader.lean` with
the 14-column entry on LEAN_PATH.

For compressed 15/12/9 fixtures, run
`lean --run CheckRecover9.lean --joint DIR ...`. This checks the
revised 384-bit nonce layout, follows the 325 chain answers, reconstructs
the 101-element polynomial and compares the solver with the full tagged
query. All six fixtures below passed. This is a reconstruction test.
It does not check the full opening or authenticate the signed file.

`TagLog.lean` proves that, given the matching unique answer and the
specified unchanged input slices, the extractor can scan the log and
copy the 202 polynomial words into the correct memory region. The
staged input code costs at most 13,650 + 19t steps. The complete extractor uses this scan in the cascade budget.
`Trial.Run.layout` derives its source conditions from the accepted execution.

The 15/12/9 native experiment accepts `--recover` with both selector modes.
The staged prover checks reconstruction and all existing sample equations
before replacing 144 bytes with the 32-byte tag. Three alternating pairs
used the same signed intermediate, matrix, eight AVX2 workers and key
indices 0 through 2. Times include process startup and local trace checks.
These are isolated terminal measurements, not stream scores.

| Key | First bytes | Selected bytes | First seconds | Selected seconds |
| --- | ---: | ---: | ---: | ---: |
| 0 | 39041 | 38769 | 12.616 | 13.704 |
| 1 | 39133 | 38490 | 12.975 | 13.047 |
| 2 | 38826 | 38084 | 15.864 | 14.990 |

The selector saved 552.3 bytes on average. Three pairs are insufficient
to establish a speed advantage.

A separate five-step development replay used the 15/12/9 AVX2 terminal
with selection and recovery. The terminal request took 26.372 s timed
and 29.529 s secure. Its proof was 38,454 bytes with 1,071 verifier
queries. Both modes chose nonces 21,870,735, 12,758,428 and 4,718,908.
All five files were byte-identical across modes. The service replayed all
nine signatures with zero refusals and zero mismatches. The prefix used
the development checkpoint driver. This run measures replay determinism
and terminal cost only.

For the signed argument check, compile `Recover9.lean` and then
`TrialReader.lean`, then run the following command with the replay directory
as `DIR` and the checked modules on `LEAN_PATH`.

```sh
lean --run CheckRecover9.lean --signed-joint "$DIR/vk.hex" "$DIR/proof-5.bin" "$DIR/statements"
```

The check uses the organiser’s signed-file parser and checks the trace
signature. The trial reader takes the compressed proof directly. It
derives the nine samples in order, solves for the missing coefficients,
checks the serialized polynomial and all nine equations, then asks the
full commitment query and checks its answer against the wire tag. The
independent reconstruction from the log runs only after acceptance.
The 38,454-byte proof passed the front, all three opening layers, Merkle
paths and public projection. Changing one bit of the signature, tag,
last opening byte or final statement caused rejection in each case.
This is an interpreter test of the executable reader. The scored badge still needs a separate run.

### Commitment and replay projections

Run `python3 -B joint.py --timed l[012]-*.json` on the generated covers.
The four objectives are expected uncompressed bytes, estimated commitment
seconds, expected mandatory trials and a Chernoff upper estimate of the
99th percentile of mandatory trials. The latter uses independent geometric
waiting times and floating-point arithmetic. The separate nonce exhaustion
filter still applies. These are planning estimates, outside the soundness proof.

The 13 covers produced 102 nondominated combinations under this model.
For 15/12/9 the estimates are 39,027.33 bytes, 16.649 seconds, 11.427M
mean trials and 43.339M for the tail. Using the baseline L1 with 11 openings
and keeping the same L0 and L2 saves about 363 bytes but increases commitment
time to 19.27 seconds and the tail to about 162M trials. Per-layer rates
extrapolate linearly from one local AVX2 signed run and omit other stream work.

### Paired compressed holdouts

Run `python3 -B stopping.py --recover --sweep`. With recovery the target
now applies to the actual compressed size. To reproduce the earlier trained
table use `--recover --target 38388`. Mandatory waits and first eligible
multiproofs are paired across policies. Each of the two holdouts uses 50,000
samples, independently of the 100,000 training samples.

| Window price / target bonus | Mean bytes (two seeds) | Mean trials (M) | p99 trials (M) |
| --- | --- | --- | --- |
| First eligible | 38917 / 38917 | 11.41 / 11.42 | 30.92 / 31.30 |
| 6 / 400 | 38436 / 38438 | 40.80 / 40.90 | 61.55 / 62.04 |
| 36 / 0 | 38800 / 38801 | 14.09 / 14.07 | 38.35 / 38.67 |

The size policy clears 38,500 bytes in 67–68% of simulations. With 25 seconds
of fixed work and 24 ms per 2^20 trials, the projected mean paired product
for 36 / 0 improves by just 0.06% over first eligible. This difference is
small relative to local timing noise. Both timing inputs are configurable.
These projections exclude service batching and do not establish replay time.

The trial tape reads now use offsets 11680 and 11744 for the middle
high block and last root. The final high block remains at 15784.
`PolyLog.source_of_taggedQuery` derives the final polynomial source
from a successful commitment query with the physical tag, tag bounds and
distinct log answers. It composes with the checked scan and copy routine.
The source and staging theorems use only the standard Lean axioms.

`JointPrice.joint_lists` shows that outside the same joint excluded
set, every adaptively selected 16-lane table satisfies all three list
limits. It accounts for 15 redundant positions per layer before applying
the 112000 / 8100 / 750 agreement thresholds. The degree limits are
24837 / 1555 / 100 and list exponents are 77 / 77 / 76.

### Conditional draw bounds

Compile `JointDraw.lean` after `JointPrice.lean`. The theorem `draw_run`
relates the actual ticket and continuation queries to the event that
every opened position lies in a selected set. It uses the existing
good-log hypothesis. `draw_mass` bounds this event by counting 40-bit
preimages in each ragged domain. `draw_price` charges at most
`εDraw × ((A+H)/A)^q` per first query, where A is agreement plus 20,
q is the opening count and the selected set has size at most A+H.
This leaves the new multipliers to be funded by the adaptive log
potential for truncated labels.

### AVX2 measurements after retraining

Three rotating-order triples used eight workers and keys 3–5 on the
same signed intermediate. Each cell gives bytes and isolated terminal
seconds. All nine fixtures passed the Lean reconstruction check.

| Key | First eligible | Size (6 / 400) | Product (36 / 0) |
| --- | ---: | ---: | ---: |
| 3 | 38923 / 12.491 | 38170 / 18.614 | 38923 / 27.815 |
| 4 | 39011 / 25.804 | 38762 / 27.473 | 39011 / 23.368 |
| 5 | 39043 / 23.936 | 38234 / 21.206 | 38481 / 26.485 |

The size policy saved 604 bytes on average with 3, 44 and 20 optional
windows. The product policy used 0, 0 and 6 windows. Its first two
proofs were byte-identical to the controls. For key 3 the same L0
CRT and leaf computation took 8.25 and 17.61 seconds on the two runs.
This variability prevents attributing the wall time differences to the
selector. These are local terminal runs without signed service replay.

### Incremental verifier cost

Across three local processes, each with two warm-up pairs and 20 measured
pairs in alternating order on CPU 19, the median paired cost of compression
was **+0.279 ms**. The uncompressed and compressed reader medians were
80.021 and 80.312 ms. Both exceed 64 ms on this core. All 60 measured
pairs accepted the same signed trial trace. In the two repeat processes,
flipping a bit at either end of the tag, in the next retained coefficient
or in the final opening byte caused rejection.

This diagnostic compared the reader at `0136e0a` with `64ca768` using a
local Lean C build at `-O3`. Both sides timed nonce decoding and
`runSeq`. The control received the 38,566-byte proof restored before
timing. The new reader received the 38,454-byte proof. File parsing,
signature verification and startup were outside timing. The standalone
build omitted three unused initializers for two finite word enumerations
and the domain key set. The evaluator, scored sources and certificate
were unchanged. Official verifier timing still requires the scored badge.

### Tagged machine and replay

Compile `JointMachine.lean` after `TagLog.lean`, before `CheckRecover9.lean`.
The physical prefix uses 15 compact rows, the 22-bit first seed, and
the trial nonce slot table. The schedule accounts for 3840 and 3072 row
bytes at the two bridges. Its 17,888 bytes matched the verifier's prefix
on the signed proof and all nine AVX2 fixtures. The fixture checker now
replays queries from the machine prefix.

`Tagged.computes` proves the contract machine computes its defined
extractor within fuel for all inputs in the contract domain.
`Tagged.program_size` checks the combined program against `progCap`.
These proofs use the shortened table rebuild and tagged loads. The end-to-end proof uses the specialized scanner and decoder in
`JointPipeline` and `JointPath`.

### Adaptive draw accounting for 15/12/9

Run `python3 -B joint_cert.py --adaptive OUT` in this directory to generate
`JointBinding.lean` and `JointLate.lean`. Check them in that order after
`JointDraw` against the certified 14-column modules. The ledger reserves
54 of 1,895 units for retroactive hits and 1,841 for the truncation bank.
`JointBinding.retro_law` supplies the retroactive term in both ledger steps.
`Trial.pricedDraw_excess` and `pricedDraw_live` connect the actual draw to
the released excess when the candidate set fits its allowance. `JointCoverage` derives such sets for accepted transcripts under the log hypotheses.

The same command emits `JointDomain` and `JointMask`. Check these next,
after `JointPrice`. The joint event costs at most 124 / 2^264 on the three
actual domains. Its conditional probability is a martingale under fresh
queries. Ordering each repeated position and its earlier mate encodes a
free bit per pair, giving a 2^(-17r) bound for r repeats through 2^24
sites. This keeps the initial expected mask charge within
(1895 + 1/16) / 2^139.

Finally check `JointLaw`, `JointPlans`, and `JointUnified` (which also imports
`JointMachine`). `JointDomain.unifiedLaw` charges the three draws at query
histories 252, 304, and 326. It accounts for adaptive table reveals,
ordinary tests, truncated labels, and the separate Fiat–Shamir potential.
`JointDomain.choose` selects a common completion outside a supplied hidden
event of mass at most 3 / 2^528. The generated `lists` and `few` theorems
give all three list and repeat bounds on that completion.

`JointDomain.secure` applies this accounting to `Trial.verify` and the
tagged machine at 2^-128 per query. It is conditional on successful-log
recovery for the selected events and relation. It does not certify the
scored entry or establish recovery.

### Accepted proofs and the last polynomial

The trial verifier passes the 32-byte physical tag directly to its final
polynomial query. `JointMachine` now proves `Trial.accepted_opening` and
`Trial.accepted_draws` by inverting the executable reader. On a log without
`FullBad`, `Trial.accepted_source` identifies the queried coefficients and
the nine checked samples. Given a sorted reader and an initialized state,
`Trial.accepted_load` proves that replay loads those 101 coefficients into
the designated registers and preserves unrelated memory.

A clean build against the verified baseline passed, as did all nine paired
recovery fixtures. The existing 38,454-byte proof passed signed verification
again with 1,071 queries. This is a replay of a saved fixture. No new timing
or score is claimed.

### Trial domain scanner

Check the generated `JointScan` after `JointDomain`. The old first-level
allocation of 2^24 words cannot hold 3,801,088 five-word groups. The trial
uses a 2^25-word stride and exact group counts 3,801,088 / 950,272 /
688,128. `Layer.extract_trial_point` relates the scan to the verifier's
query at every trial coordinate. `TrialRows.coord_sem` and
`TrialRows.collect_run` prove the address calculation and distinct-row
selection given a correct row probe.

Check `JointPipeline` after `JointScan` and `JointMachine`, then build
`JointUnified` against that pipeline. Its extractor now runs the trial
scanner, reads the 2^25-stride table, and follows the 24/22/22-level
ragged trees. The checked terminal size is 471,234 statements, and
`Tagged.trial_program_words` gives 1,031,969 statements for the complete
program, 16,607 below the cap. `Tagged.trial_computes` proves execution
within `XB.fuel6B`. `JointCertified` applies the decoder proof to accepted logs.

Build `JointPath` after `JointPipeline`. It proves the path split for
present and absent rows, probe correctness given coverage and tables,
and batch decoding given selected rows with at most four mismatches.

`JointLayer` builds on `JointPath`. Its `TrialMatches.decode` proves
selection of distinct visible coordinates and reconstruction on each
shortened domain given the degree, visibility, repetition and error bounds.

`JointCarry` proves that the 2^25-stride scan preserves unconsumed
domains and stored challenges. `JointRun` proves `Input.TrialFacts.run`
from a fresh extractor tape through all three decoders. Its hypotheses
include the actual tagged polynomial source, replay history, root entries
and `TrialMatches` at each cutoff. The accepted-log proof must supply them.

`JointEntry` defines the experimental recursive submission. Its terminal
branch checks the physical replay prefix and the 19,638-byte machine
window before running the tagged verifier. `JointFinish` proves `certificate_of_rows`
(in namespace `TrialEntry`). This connects the unified probability law, recursive
branches, machine execution, child checks, and witness emission to
`CertificateR`, conditional on `RowsRecovered` for one event schedule.

`JointHidden` proves that adaptively chosen layer polynomials whose
coefficients depend only on the other domains lose at most 3 / 2^528
together, provided their degrees exceed four and fit the decoder.
The 24-bit domain bound uses the tighter 16-bit degree bound.
`JointDomain.choose_visible` combines this with the plan and list bounds
to choose one common completion.

`JointPulls` proves that the trial agreement thresholds imply the row
quota and at most four mismatches under the folding hypotheses.
`JointSeed` uses the full marked-family exclusion for all lane counts
through six. It bounds candidates by 2^92, keeps the 2^-256 collision
reserve, and checks all three joint seed windows. The guarded dispatch
(`VTw.VwithS TrialEntry.dispatch`) accepted the 38,454-byte signed fixture
with its original 1,071 queries. This is a functional check only.

`JointFold` derives the selected message and `TrialMatches` from the
four assigned round tests, public equations and row coverage.
`JointRoutes` and `JointPolicy` assign the tests to replay histories
and prove that their follow-up queries avoid the sampled domain keys.

`JointExceptions` bounds exceptional positions by the charged ragged
tree hit weight. `JointEvents` instantiates the 15/12/9 route, including
the compact grid, replay-based weights, shortened probes and terminal
polynomial. `JointQuota` proves `concrete_law` and the draw quota for
that schedule. The quota uses the actual draw transcript and requires
coverage of each sampled index by a matching row or an exceptional path.

`JointCapture` recovers the trial seed and fold queries from the log.
`JointEvidence` proves that successful reads yield authenticated rows
for the ragged trees. `JointExecution` assembles these into a three-layer
execution from a seeded opening, preserving the terminal token and
the restored polynomial. `JointAccepted` connects this execution to the extractor replay.

`JointHistory`, `JointReplay` and `JointAccepted` prove that acceptance
under the layout guard and absence of full-digest ambiguity imply
`TrialEntry.Executed`. All 325 replay positions use the trial schedule.
This includes the middle fold at byte 11,912 and the final fold at
16,016 in the virtual prefix. The proof yields `Input.TrialCaptured`
for the physical extractor input and the checked public equation.

`JointTrail` identifies seed inputs and frozen log prefixes.
`JointFrontData` proves uniqueness of the front claim using the trial
schedule, including histories that extend past the first layer.
The concrete event schedule now uses this claim for its weights.
`JointPost` assigns the seed and four fold tests to a replayed layer
and proves row recovery given its equations, coverage and visibility.

`JointLater` reconstructs sampled rows and both subsequent weights.
`JointSwitch` proves switch pricing against trial evidence and the
public endpoint equation. `JointGrid`, `JointRoots` and `JointPosted`
connect the selected grid, all three log roots and per-layer test
assignments to the trial execution.

The trial layout compares three root slices and the two early high
blocks against the decoded proof. `JointBytes` proves that these inputs
and the tagged query supply the machine's polynomial sources.
`JointVisible` derives the three degree and independence conditions
from the actual high-block guards. `JointFreeze` proves row equality on
an unambiguous prefix. The new slice guard accepted the same signed
38,454-byte proof and consumed all 1,071 queries.

### End-to-end 15/12/9 certificate

`JointCertified` proves
`Packed674.Columns14.TrialEntry.certified : CertificateR XB.declared6B submission`
inside the trial namespace. The knowledge error per query is 2⁻¹²⁸ at
the contract log cap of 2¹²⁰. Completeness error is zero. The machine
uses at most 2⁴⁸ + 8,192t steps for an input of t words.

`JointHits` identifies competing and late requests in each ragged
tree. `JointBind` charges a late path to the draw that preceded it.
`JointCoverage` shows that every sampled position either matches the
selected polynomial or belongs to the charged exception set. This
discharges the hypothesis of the adaptive draw quota. The last layer
uses the logged polynomial, then recovery proceeds through the middle
and first layers. The three layers share one completion of the log.
`TrialEntry.rows` supplies the resulting machine facts and compact grid
relation to `certificate_of_rows` without any extra hypotheses.

#### Reproduce the Lean check

Use the 14-column baseline at `ee2cbc5` for the compiled submission
dependencies. Put its checked Lean library and the organizer libraries
on `LEAN_PATH`. From this directory use an absolute scratch path in
`OUT` and the three short-layer JSON covers generated above. The
following commands generate the 45 adaptive modules and compile the
54 modules in dependency order. The generator reads templates from the
current worktree.

```bash
set -e
mkdir -p "$OUT"
for i in 0 1 2; do
  python3 -B joint_cert.py "/tmp/short$i.json" "$OUT/ShortLayer$i.lean"
done
cp Recover9.lean TrialReader.lean JointPrice.lean JointDraw.lean TagLog.lean JointMachine.lean "$OUT/"
python3 -B joint_cert.py --adaptive "$OUT"
(
  cd "$OUT"
  export LEAN_PATH="$OUT:$LEAN_PATH"
  for m in Recover9 TrialReader ShortLayer{0,1,2} JointPrice JointBinding JointDraw JointLate \
    JointDomain JointScan TagLog JointMachine JointPipeline JointPath JointLayer JointCarry \
    JointRun JointMask JointLaw JointPlans JointUnified JointEntry JointFinish JointHidden \
    JointPulls JointSeed JointFold JointRoutes JointPolicy JointExceptions JointCapture \
    JointEvidence JointExecution JointHistory JointReplay JointAccepted JointTrail \
    JointFrontData JointEvents JointQuota JointPost JointLater JointSwitch JointGrid \
    JointRoots JointPosted JointBytes JointVisible JointFreeze JointHits JointBind \
    JointCoverage JointCertified; do
    ps -eo pid,etime,rss,comm --sort=-rss | head
    lean -j2 -s65536 -o "$m.olean" "$m.lean"
  done
  LEAN_NUM_THREADS=1 leanchecker -v JointCertified
)
```

Lean reports only `propext`, `Classical.choice` and `Quot.sound` for
the final theorem. In addition to the single-module check above,
a local `Lean.Kernel.Environment.replay` run checked 3,401 declarations
from all 54 modules together against the imported baseline. All 11
`test_joint` model tests passed. This checks the experimental submission. Packaging
it for the scored entry, running the full harness certificate gate and
measuring the compiled badge remain release checks.

### Packaging the 15/12/9 candidate

Use the repository development shell with NumPy and SciPy available to
Python. Start at the repository root with the packed release, matrix and
handoff assembly described above. The generator reads the original
list-bound templates from commit `4b7ec16e9be0b6dc705023800aac6b3ccdc8a71c`.
The three inputs in `joint_covers.json` are the integer covers from
the layer search. Lean checks the inequalities again during the build.

```bash
u=submissions/final/packed674/unified
export PACKED674_STAGE=/path/to/packed-release
export TERMINAL_COLUMNS=14 TERMINAL_DRAWS=15-12-9 UNIFIED_CPU=v4
out=$(mktemp -d .lake/joint.XXXXXXXX)
bash "$u/terminal/package-native.sh" "$out/build" "$matrix" "$out/native" "$handoff"
bash "$u/package.sh" "$out/native" "$out/package"
(cd "$out/package" && sha256sum -c SHA256SUMS)
```

The staged native terminal uses coefficient recovery and a selection
target of 38,388 bytes to reproduce the signed fixture's policy tables.
The archive `unified.tar.gz` contains only the scored files under
`submissions/final`. Unpack it into a fresh harness tree with an empty
submission directory, then run `rf-cert final`. The packaging script
selects `TrialEntry.certified` from the assembly marker. Leaving both
layout variables unset retains the 11-column packaging path.

For local replay build the standalone driver using the same two layout
variables with `FINAL_ASM` and `UNIFIED_CPU` unset. Source
`terminal/cpu.sh` and set `FINAL_FLAGS="$RUSTFLAGS -C target-feature=+crt-static"`
for `terminal/build-final.sh`. With a five-step signed stream and a
successful certificate directory, measure the compiled verifier using
`python3 -B "$u/check_final.py" "$run" "$oracle" "$stream" --steps 5`.
On Nix systems add `--loader "$(gcc -print-file-name=ld-linux-x86-64.so.2)"`
when needed. The script checks the verifier digest, pins one core, runs
three warmed processes, then checks two wrong statements and one altered
opening.

### Local gate and compiled verifier, 15/12/9

The packaged entry passed `rf-cert final` with no rejection or provisional
reasons. The clean build took 1,020.5 s, the Lean comparator 460.1 s,
the gate 73.6 s and the badge build 103.3 s. The gate reported only
`propext`, `Classical.choice` and `Quot.sound`. The prover linked to
41,895,736 bytes. The last layer uses separate proofs for 29 bands
and splits the source into four modules to stay within the build's
address-space limit. The 544 files in the archive matched the gate inputs.

- Archive SHA-256 `000202f8a154e7d517b428c9e17712aa02a180eae10cf215fc8d55cdd5843cd4`
- Verifier SHA-256 `f89dce611fc163f0f95867c7ab09f849d329bbe6cfd2ef3ade6b43e451e495c8`
- Signed fixture SHA-256 `856bede228bac51a9ded2c72b019d6acd8077d61bcac06f26e3ae5a5d9d1ce2e`

The compiled verifier accepted the five-step AVX2 replay fixture in all
six fresh processes on CPU 19 of an Intel Core i5-14500. The proof was
38,454 bytes, the signed file 170,804 bytes and the trace 1,071 queries.
Each batch used a separate fourth process to reject a flipped statement
bit, the first child statement and a changed opening.

| Batch | Verification times (ms) | Median (ms) | Startup through warm-up (s, all four processes) |
| --- | --- | ---: | --- |
| First | 81.577, 106.530, 107.376 | 106.530 | 17.489–18.429 |
| Repeat | 75.837, 136.090, 76.413 | 76.413 | 11.990–12.363 |

Both medians exceeded the 64 ms cap. The first batch also exceeded the
16 s startup cap. These local runs use the digest-checked verifier and
a development fixture. The AVX-512 package still needs a 16-step run on
the target hardware. The candidate remains opt-in.

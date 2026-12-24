# Joint intermediate proof

This experiment targets a final proof below 40 KiB (40,960 bytes). The
[41-opening release](../YUKON.md) remains the certified entry. The diagnostic driver
in [build.sh](build.sh) ends at the joint proof, which is an input to the joint
terminal circuit. Its output will fail a check against the parent statement.

## What is shared

At the last step let A be the running statement and B the fresh leaf
statement. The driver takes the previous argument and the new leaf argument,
discards their signatures and requests one signature over the concatenation
of their verifier traces. The service recomputes all answers. The driver
checks the answers and signature before emitting the packet.

The 225,256 proof bytes are the eight-byte tag `SJoint01`, 95,800 bytes
for A and 129,448 bytes for B. Both components use their existing WHIR
commitments. The packet derives A and B from the respective headers. For
either requested statement it runs both component verifiers in the same
order. Any other statement is rejected. In particular it cannot serve
directly as a proof of `nodeStmt A B`.

[Joint.lean](Joint.lean) proves that a single replay and signature check,
together with the contract caps, suffice for the node witness with the
same packet in both slots. [JointSecurity.lean](JointSecurity.lean)
proves knowledge soundness for the extended verifier against its own
recursive acceptance predicate. The extractor reads the log and selects
the component for the statement being extracted. It does not rely on
signature unforgeability. The two components share the same potential.
The intermediate query bound is 2,880 and the full dispatch retains 16,384.

The outer witness can retain the two trace sections and one signature.
[JointWitness.lean](JointWitness.lean) reassembles both argument bodies.
Alternatively [JointPrivate.lean](JointPrivate.lean) reconstructs the
queries from proof bytes and answers. The private payload for that representation
is 225,256 + 2,112 × 32 + 4,776 = 297,616 bytes before auxiliary columns.
The packet has no second signature and needs no copy of either child’s
original private prover state.

## Terminal cost

[rows.rs](rows.rs) constructs padded Keccak messages using the independently
checked previous statement, verification key, fresh root and count.
The single trace has one domain tag and one final padding block. The fresh
statement must equal the leaf digest computed from the outer header.
This check makes no inference about equality of Merkle preimages.
[JointLayout.lean](JointLayout.lean) proves the resulting statement equality
and checks the arithmetic for the measured trace lengths.

| Rows, end excluded | Work |
|---|---|
| 0–2752 | One trace digest, with 158,063 and 216,191 bytes of entries |
| 2752–3151 | 133 WOTS chains, three steps each |
| 3151–3183 | One WOTS key leaf |
| 3183–3199 | Key authentication path |
| 3199–3200 | Previous node statement |

The diagnostic above uses exactly 25 groups of 128 rows. The terminal
witness also fills row 3200 for the fresh leaf and row 3201 for the
second verifier’s node input. It zeroes unused message inputs and
computes all six states for every row in the 29 groups.
Both schedules still require a 12-bit row address. A saving in Keccak work
does not imply a proportional saving in proof bytes.

[states.py](states.py) instead stores four states per permutation, one
every six rounds. It checks each final state against the harness and
verifies the signature chain endpoints, key leaf, path and previous
statement. [JointCapacity.lean](JointCapacity.lean) counts the words
in dense storage. Six states and the trace alone require 526,784
64-bit words, exceeding the 524,288 available in a half-size stack.
Four states, the padded trace and one signature leave 156,907 words.
The current typed page maps alone require 183,744 and 229,504 words.
Lean proves that these pages do not fit even before counting bit planes.
The implementation therefore keeps the 21-bit stack and six four-round
segments. The algebraic checks cover 3,712 rows, including zero-input
permutations beyond the 3,202 rows used for the messages.

## Evidence and remaining work

The three-step x86-64-v2 development run used full-size leaves, seed 674
and an extended timeout. The packet was 604,302 bytes including the
signature and trace. The diagnostic badge accepted it under A and B and
rejected the parent, truncation, changed tag, changes to either argument
and a changed signature. Lean reconstructed the proof and trace byte for
byte. Direct checks of A and B each took over four seconds on this host.
These checks do not measure terminal verifier time.
All three secure outputs matched byte for byte. The service replayed all
five signatures with no refusals or mismatches. The timed run took 449.132 s
and secure replay took 459.223 s, well above the competition limits.

[JointWiring.lean](JointWiring.lean) connects the typed and sponge
constraints to both verifier replays. [JointFinish.lean](JointFinish.lean)
writes the same signed packet to the two child slots. The front selector
in [JointXBranch.lean](JointXBranch.lean) extracts for either requested
statement. [JointXReady.lean](JointXReady.lean) combines these results
into the certificate used in the generated Solution.

The offline witness generator in [native](native) checks both typed
matrices and the shared accumulator. The independent Python check on
step 3 matched 611,848 physical words and found no overlap with the
421,440 typed and bit-plane words. The field audit checked the two
sponge claims, all 32 conjugate evaluations and their batched opening.

The integrated package from `4547f49` passed a clean `rf-cert final` run.
The Lean kernel accepted the solution with no provisional reasons. The
organiser linked a 33,789,792-byte prover. The 470-file entry totals
167,248,346 bytes. Its reproducible archive SHA-256 is
`86077cb772dccc73e8030df8d249faa8ba39a6b37077ad6145272c95e760d71a`.
The certificate alone does not establish runtime eligibility.

## Size estimates

[size.py](size.py) screens the existing numerical bands and then samples
5,000 Merkle path costs with the release model. The best screened
18/13/9 schedule had a median of 43,397 bytes and a 95th percentile of
43,768. None met the target. A hypothetical halving of the entire stack
gave a median of 41,236 bytes and 621 of 5,000 below target. The joint
layout alone does not halve the stack. Neither forecast establishes
soundness, timing or an actual final proof size.

The following half-stack projections are **infeasible with the current
typed page maps**. They are retained for comparison only.

The candidate in [JointParameters.lean](JointParameters.lean) uses domains
of 2²², 2²¹ and 2²¹ with 18, 13 and 9 openings. With nonce windows of
256, 80 and 96 million, the model gave 40,388 bytes at the median and
40,667 at the 95th percentile. Of 5,000 samples, 4,999 met the target.
This assumes an unchanged front and a 64-coefficient low polynomial.
The windows are 16 times the baseline and have no service timing result.

Lean checked the seed inequalities with the release cutoffs, the row
arithmetic and label loads. [price.py](price.py) regenerated 90 numerical
bands. Lean checked coverage and each band against its new layer. These
are standalone numerical checks. The protocol still needs to connect
the actual committed polynomial and its degree to these layers.

[stop.py](stop.py) models a deterministic stopping rule. Stop the first
layer at 9,300 path bytes or less. In the middle layer allow the remaining
space up to 40,959 bytes after reserving 4,942 for the last path. Take the
first eligible last opening. When a window misses its size goal, keep the
best eligible result, continuing until the first hit if necessary.
In 5,000 simulations the mean fell from 464 million to 151 million attempts.
4,982 samples met the target, with median 40,698 bytes and p95 40,884.
This leaves only 75 bytes at p95 for any growth in the fixed part.
[Validation output](validation.txt) includes the three-step replay,
diagnostic gate results and simulations. Neither gate run certifies
a terminal submission.

## Reproduce

Use the repository Nix shell after building the packed release. Set
`RUN` to the baseline rf-cert run directory, `ORACLE` to the service
binary, and `PACKED674_STAGE` to the native release stage.

```bash
p=submissions/final/packed674
j=$p/joint
out=$PWD/.lake/joint-test
bash "$j/build.sh" "$out" 3
bash "$j/rows.sh" "$out"
python3 "$p/integrated/replay.py" "$out/prover" "$ORACLE" "$out/stream" \
  --cpu v2 --steps 3 --timeout 1200 --require-joint
bash "$j/lean.sh" "$RUN" "$out/lean" "$out/stream" 3
python3 -B "$j/size.py" "$RUN/work/tree/submission/PackedBands.lean"
python3 -B "$j/stop.py"
```

For the signed membership tests, use a diagnostic badge compiled from
`JointCheck` with root `Packed674.JointInner.diagnostic_secure` and
badge definition `Packed674.JointInner.diagnostic`. Both binaries must
be visible inside the Nix Ubuntu environment.

```bash
rf-yukon python3 -B "$j/check.py" "$BADGE" "$ORACLE" "$out/stream" 3 "$out/joint_rows"
python3 -B "$j/states.py" "$out/stream" 3
```

To check the physical stack after the diagnostic writes `joint.header`
and `joint.rows`, run the following in the same shell.

```bash
bash "$j/native/build.sh" "$out"
python3 -B "$j/native/check.py" "$out/joint_stack" "$out/stream" 3 \
  "$out/checked.stack" "$PACKED674_STAGE/submissions/final/lean"
```

## Assemble the Lean entry

Use a fresh output directory and the prior 41-opening release’s
`rf-cert` run. The two commands below reconstruct the Lean modules,
then combine the joint modules in dependency order. This reduces the
number of Lean processes during a clean build.

```bash
python3 -B "$j/release.py" "$RUN" "$out/unbundled"
python3 -B "$j/bundle.py" "$out/unbundled" "$out/entry"
```

The generated entry contains `claim.json` and `lean/`. For a development
check, run `python3 -B "$j/incremental.py" "$RUN" "$out/entry" "$out/cache"`.
This uses existing dependencies. For certification, place the generated
entry at `submissions/final` in a fresh prepared organiser checkout and
run `rf-cert final` there. Inspect `certificate.json` separately from
the subsequent native link. The intermediate driver cannot be used as
the terminal prover.

## Native terminal and package

The diagnostic driver above stops at the signed intermediate. The terminal
adapter in `native/` signs the same intermediate, places the common witness
on the packed stack, runs the sponge and typed phases, and opens the combined
claim. Its release selector runs on step 16. The short build changes the
selector in a separate directory for development.

Use the Nix development shell from the repository root. Set
`PACKED674_STAGE` to the prepared workspace from the
[packed build](../integrated/build.sh), `RUN` to the prior packed certificate
run, and `oracle` to the organiser's rf-oracle executable. Use fresh output
directories and run one build or stream at a time.

```bash
j=submissions/final/packed674/joint
bash "$j/native/terminal.sh" "$short" 3 --portable
python3 -B "$j/../integrated/replay.py" "$short/prover.bin" "$oracle" \
    "$short/stream" --steps 3 --cpu v2 --timeout 1200 --require-terminal
bash "$j/package.sh" "$RUN" "$out"
```

The package builder writes `submissions/final/`, a checksum manifest, and
`joint.tar.gz` under the requested directory. It checks the season file
caps. Run `rf-cert final` in a prepared checkout containing this entry.
Check both certificate and prover records. For a local full replay, set
`cert` to that run directory and use the binary from its prover build.

```bash
python3 -B "$j/../integrated/replay.py" "$cert/bin/prover" "$oracle" \
    "$out/stream" --timeout 1200 --require-terminal
python3 -B "$j/native/check_terminal.py" "$cert" "$oracle" "$out/stream" \
    --loader "$(gcc -print-file-name=ld-linux-x86-64.so.2)"
```

The local timeout allows development on the portable CPU path. It gives no
evidence of meeting the official 20-second step limit. The checker recomputes
the statement from the input blocks, verifies the badge digest and measures
three fresh processes. It also checks rejection for a different statement and
a changed opening. Only the official runner determines timing eligibility.

## Current three-step measurement

Commit `53250a7` produced a 43,641-byte terminal proof with 1,172 verifier
queries. The timed and secure files matched at all three steps. The service
replayed six signatures with zero refusals and zero mismatches. The final
signed file was 189,696 bytes with SHA-256
`80ac84172ac6ca43f583f156d4627ce83cbe5e56fed8ba4614cace7933079180`.

The original certified badge took 335.084 seconds for one extended check.
The generated verifier rebuilt a 512-entry table for each lookup. Commits
`d349daa` and `4547f49` factor the address into a high row and a low
offset. The verifier shares high-row sums between adjacent ranges and
uses a direct dot product for each occupied eight-word block. Two boundary
rows retain per-lane evaluation. The Lean equivalence proofs are in
[phase_sponge](phase_sponge/fact.py).

The clean certified badge from `4547f49` accepted the same signed file in
three fresh single-threaded processes after the harness warm-up. The runs
took 69.715460, 68.669465 and 67.783925 ms. It rejected the preceding
statement and a changed opening. The median projects to 98.20 ms at
1.43×, above the 64 ms cap.

The [updated calibration](../ratios.csv) multiplies the local time by each
recommended factor. These estimates use full-size leaves in a shortened
stream. The intermediate values are maxima over the first two requests.

| Component | Local | Factor | Estimated Yukon | Cap |
| --- | ---: | ---: | ---: | ---: |
| Lean cold build | 1,115.5 s | 0.82 | 914.71 s | 1,200 s |
| Kernel replay | 430.5 s | 1.28 | 551.04 s | 600 s |
| Gate | 67.7 s | 1.09 | 73.79 s | 120 s |
| Badge build | 85.4 s | 1.23 | 105.04 s | 180 s |
| Verifier | 68.669465 ms | 1.43 | 98.20 ms | 64 ms |
| Timed intermediate | 209.138 s | 0.0041 | 0.857 s | 20 s |
| Secure intermediate | 238.596 s | 0.0150 | 3.579 s | 20 s |
| Timed terminal | 237.545 s | 0.0210 | 4.988 s | 20 s |
| Secure terminal | 238.404 s | 0.0350 | 8.344 s | 20 s |

The 1.43 verifier multiplier puts the local cap at 44.755 ms. Reserve the
0.0052 timed and 0.0162 secure total multipliers for a full 16-step stream.

# Packed #674 native integration

## Current 41-opening release

See the [release notes](../YUKON.md) for the #939 CRT port on #946, domain sizes, build instructions and certification results. The fixed portion is 21,752 bytes. The historical measurements and configurations below predate this change.

[build.sh](build.sh) combines the pinned #674 prover assembly with the #939 CRT encoder in the #901 source tree and packed PCS. The scored entry is untouched. The output directory contains the GNU assembly for one static executable. The archived dispatch chooses v4 on a compatible Zen 4, with a portable engine for the other tiers. The #674 front and the new opening each keep a separate service client. Each client is limited to 12 pooled connections and 8 I/O workers, leaving room for the signing connections under the service limit of 32.

[splice.py](splice.py) checks all three source hashes and patches the terminal B branch. [entry.rs](entry.rs) commits to the native stack in that process, hands the six answers to the original front, batches its two claims, evaluates the opening, replays the verifier trace, signs and checks the signature. The proof has 21,752 fixed bytes followed by the three ordered Merkle multiproofs. The trace retains the original query order.

## Running locally

Run from the repository root in the Nix development shell. The input archives use the hashes in [inputs.sha256](../inputs.sha256). Alternatively leave `PACKED674_INPUTS` unset to use the Git objects identified by [the preparation script](../build.sh). If the shell splits static glibc into a different output, set `GLIBC_STATIC_LIB` to the directory containing its `libc.a`.

```bash
export PACKED674_STAGE=.lake/674work/native-agent/release
export PACKED674_INPUTS=.lake/674work/inputs
p=submissions/final/packed674/integrated
oracle=service/target/release/rf-oracle
bash "$p/build.sh"
taskset -c 0,2,4,6 bash "$p/short.sh" "$oracle" .lake/674work/native-agent/three-capped \
  --timeout 1200 --request-lock /tmp/rf674-native.lock
taskset -c 0,2,4,6 python3 "$p/replay.py" "$PACKED674_STAGE/prover.bin" "$oracle" \
  .lake/674work/native-agent/release16 --timeout 1200 --request-lock /tmp/rf674-native.lock
```

[short.sh](short.sh) creates an isolated diagnostic executable. Two comparisons in v2 select the final proof at child signature index 2 (step 3) instead of 28 (step 16). The short executable must stay out of the submission. [replay.py](replay.py) runs a fresh process in bubblewrap for each request and computes the statement chain independently using the harness digest helpers. The leaf seed for step `i` is SHA-256 of the UTF-8 string `packed674/674/i`, substituting the decimal one-based step number for `i`. The real oracle service chooses fresh keys, so proof sizes and hashes can change across runs. Only timed processes see `oracle.key`. A successful secure run requires equality of each signed output, matching signature counts, and zero replay mismatches.

### Staging and replay

Run `python3 submissions/final/packed674/stage.py --release` from the repository root after preparing the #674 modules, generated #901 imports and release assembly. The script renders the official challenge from #674’s claim, instantiates `candidate packedProgram`, and uses `Packed674.Machine.packedCertificate` from `PackedCertified.lean`. It prints the temporary output directory under `.lake/674work`. Its `entry/` contains the submission and `manifest.json` records source hashes, module grouping and cap checks. The unbundled `Solution.lean` outside `entry/` can also be checked against the individual source modules.

The `--candidate-check` option builds a diagnostic entry with the same submission and a conditional interface check. It omits the required `certified` declaration. For either mode, put the compiled staged `Solution` and its dependencies first on the Lean path before replaying a terminal proof.

Use the printed temporary directory as `$stage`. [The development builder](../verify_stage.py) checks the source manifest and reuses an existing module only if its source and transitive source digest match. It writes build artifacts beside the entry. Add `--cache` with an earlier staged directory to reuse matching bundles. Pass `--lean-path` with a file containing the organiser Lean search path if it is unavailable in the current shell. Set `COMPARATOR_HOME` to the installed comparator if it is outside this checkout.

```bash
python3 "$p/../verify_stage.py" "$stage" --compare
export LEAN_PATH="$stage/olean:$(cat "$stage/organiser-path")"
```

The optional comparison renders the challenge from `$stage/entry/claim.json` and runs the installed comparator on both exports. It does not run the sandbox, gate or benchmark. Omit `--compare` for diagnostic stages.

```bash
lean -j1 --run "$p/SignedReplay.lean" .lake/674work/native-agent/three-capped 3
```

[SignedReplay.lean](SignedReplay.lean) checks that the staged submission is the packed candidate, tests the three high-degree blocks and invokes `RFBadge.check` against the independently computed statement. This interpreted check provides no kernel certificate or compiled badge timing. The original three-step check below used an earlier development driver with the packed verifier substituted into #674’s submission.

## Three-step result, 2026-12-22

All three outputs matched byte for byte. The signed Lean check accepted the final **45,877-byte** proof, 75 bytes above the nominal 45,802-byte target. The interpreted Lean check took 137.578 seconds wall time. The oracle reported five signatures, five replays, zero refusals, zero mismatches and zero remaining connections.

The test used four cores of an Intel Core i5-14500, the v2 software-field fallback, and 131,072 blocks per leaf. Timing starts at `go`. The local diagnostic extended both the service idle timeout and the process timeout to 1,200 seconds to accommodate the fallback. Every request exceeded the official 20-second step cap and the 15-second target. Startup times were below the 10-second cap and the three proofs were below the 1 MiB cap. This shortened test cannot establish official performance or eligibility.

| Step | Proof bytes | File bytes | Queries | Timed ready s | Timed step s | Secure ready s | Secure step s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 129,448 | 350,431 | 1,226 | 1.165 | 247.355 | 1.267 | 258.728 |
| 2 | 95,800 | 258,655 | 886 | 4.310 | 313.056 | 4.201 | 327.526 |
| 3 | 45,877 | 199,071 | 1,223 | 4.227 | 349.056 | 4.216 | 372.621 |
| Total | | | | | 909.466 | | 958.875 |

The final packed stage took 100.807 seconds in the timed pass and 117.925 seconds in the secure pass. The three timed commitments spent 8.569 seconds encoding, 2.287 seconds hashing leaves and 0.798 seconds hashing internal nodes. The first, middle and last multiproofs contributed 10,780, 7,309 and 5,012 sibling bytes. The local service's final counters were 106,503 requests, 102,051,976 queries and 22,270,918,018 query bytes.

| Artifact | SHA-256 or public value |
| --- | --- |
| Release binary | `0035457813fc8de30d593b29e960c99d300868fbbbee5809651bd517385706d1` |
| Diagnostic binary | `1c268fd9ceb2c098a64d7c90646ea141282473eea19dc86ef23cf483479ea2f4` |
| Oracle binary | `111bd395eaca3f77988de3d29406fb5959b18fe52a6418cc1ab5510b356b4e90` |
| Verification key | `5cd0db33ab0faab339540abdc330a020a9b72271bf3cc77cb533b41495e7eeb8` |
| Step 3 statement | `ba7d304c57fc536e4b90b889d2f11158b57511dafed9458b19ade9530626702c` |
| Signed file 1 | `3ae85a8d53008317e445198d075619ddcfe48c41bcc9cd7592ec5d0e18711a70` |
| Signed file 2 | `4499d2a9d75310fd1eef4726282d42a770a293a86c42b1f93354629129a2cf3b` |
| Signed file 3 | `68fa924f031d460adb37e534f1e45eb603c0c9f7698cd0a5050ef6544ff06b1d` |

## Full 16-step release diagnostic

With seed 674 and a fresh oracle key, the release assembly produced a **45,226-byte final proof** in a 196,131-byte signed file with 1,202 verifier queries. All four 16-byte field words in each high-degree block at offsets 7,232, 13,640 and 20,304 were nonzero. The three multiproofs accounted for 22,450 bytes on top of the fixed 22,776-byte payload.

All 16 secure outputs matched the timed files byte for byte. The service replayed all 31 signatures with zero refusals, zero mismatches and no live connections at completion. The secure pass took 5,301.047 seconds, with a maximum startup of 5.616 seconds. The final secure step took 359.093 seconds, including 97.003 seconds in the packed stage. The service’s final counters were 687,116 requests, 390,882,916 queries and 134,010,400,073 query bytes.

The Lean interpreter loaded the staged `Solution.olean` and checked the file using `RFBadge.check Challenge.submission`. It accepted step 16 in 140.203 seconds of interpreter wall time. This does not measure the 64 ms compiled badge cap.

The four-core local v2 run used the same extended timeouts as the three-step diagnostic. Its timed pass took 5,077.512 seconds including a 350.947-second final step. The largest proof was 129,448 bytes and maximum startup took 5.391 seconds. The size and startup checks passed. The timed pass alone exceeded the 2,000-second stream limit and every step exceeded both the 20-second limit and the 15-second target. These measurements do not establish timing on the official Zen 4 runner.

The final packed stage took 96.588 seconds. Encoding plus tree hashing took 11.138 seconds across the three commitments. The remaining packed work includes the recursive front, folding, nonce search, opening and trace reconstruction. Signing follows this timing interval.

| Layer | Encode s | Leaves s | Internal nodes s | Search and open s | Sibling bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 5.109 | 0.963 | 0.339 | 1.094 | 10,377 |
| Middle | 2.046 | 0.712 | 0.203 | 0.829 | 6,970 |
| Last | 0.961 | 0.572 | 0.233 | 0.564 | 5,103 |

| Artifact | SHA-256 or public value |
| --- | --- |
| Verification key | `effba9b14750115854681b82db8ecbcc5f418c212fd52dcd820ca72bac21cf97` |
| Step 16 statement | `0ac183b85f5f158673d493263bfe59f6034283d219a6476d07b1013ed4b046a7` |
| Signed file 16 | `4bee9bb45ded9899e5454a1d0ca37c9d86abd287c191ce1e03460fcedb025db5` |

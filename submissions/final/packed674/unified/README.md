# Unified WHIR and unary BEEP

## Current final submission

- [Build and package the AVX-512 terminal](terminal/package.md). The release stages
  [fast11](terminal/fast11/mod.rs) and the shared [opening code](../opening.rs).
- [Logical proof layout](terminal/fast11/wire.rs) collects the three sibling paths
  after the fixed fields. [Transport encoding](terminal/fast11/compact_wire.rs)
  packs the nonces and moves the path tail into vacant slots. The verifier reads
  the logical layout in transcript order.
- [Lean entry point](../../lean/Solution.lean) certifies the recursive verifier.
  [PackedBundle0301](../../lean/PackedBundle0301.lean) defines the row codec,
  Merkle query sizes and opening checks.
- [Compact L0 measurements](terminal/compact_l0/README.md) include separate
  [tree benchmarks](terminal/compact_l0/bench/), a [standalone proof experiment](terminal/compact_l0/experiment/)
  and [local AVX2 tools](terminal/compact_l0/local_avx2/). The release build uses none of these.

## How the pieces fit together

Steps 1–14 build the recursive proof. Step 15 writes the signed checkpoint.
Step 16 reads that checkpoint, proves the last leaf and produces the terminal
proof. The harness builds [the checked-in assembly](../../prover/) and
[the Lean modules](../../lean/). Rust changes take effect on the runner
after [rebuilding the terminal](terminal/package.md). The Lean files under
`packed674/` are development inputs and experiments.

### Prover and wire format

1. [The profile](terminal/fast11/profile.rs) sets domain sizes, query counts
   and nonce bounds. [Domain sampling](terminal/fast11/domain.rs) gives the
   prover and reader the same points in batches and individually.
2. [The tree](terminal/fast11/tree.rs) hashes 176 bytes at L0. The fold uses
   all 256 bytes. [Opening serialization](../tree_shared.rs) writes 256 bytes
   at L0 and L1, then 240 at L2 where the reader recovers the last field.
3. [The front](terminal/fast11/front.rs) packs the transcript prefix.
   [Assembly](terminal/fast11/wire.rs) moves paths after the openings.
   [Transport](terminal/fast11/compact_wire.rs) stores nonces and path bytes
   in unused slots. [The reader](../opening.rs) determines the signed
   opening queries by replaying the logical proof after the signed prefix.

### Verifier and certificate

Start at [Solution](../../lean/Solution.lean) and follow `certificate_of_wiring`
in [UnifiedCertificate](../../lean/UnifiedCertificate.lean).
[TerminalWiring](../../lean/TerminalWiring.lean) supplies the final argument
that the extracted packet satisfies the child checks.

| Change | Lean entry points |
|---|---|
| Front, row layout or transport | [SparseVerifier](../../lean/SparseVerifier.lean) restores and checks the logical proof. [CheckCompact](terminal/CheckCompact.lean) compares it with Rust fixtures. |
| Proof tags | [UnifiedDispatch](../../lean/UnifiedDispatch.lean) handles byte 7 equal to 50. [JointDispatch](../../lean/JointDispatch.lean) handles 49, then falls back to the sparse verifier for 2 and 3. |
| Recursive acceptance | `preserve_signed` in [JointDispatch](../../lean/JointDispatch.lean) lifts agreement on accepted traces through witness-encoded children. Each extension proves its own `dispatch_eq`. |
| Log extraction and error bounds | [UnifiedSimulation](../../lean/UnifiedSimulation.lean) recovers the witness. [UnifiedSecurity](../../lean/UnifiedSecurity.lean) combines the cases and bounds the verifier queries. |

[Earlier experiments](Development.md) cover the checkpoint, intermediate
argument and historical timings.

## Release staging and badge checks

Follow [native packaging](terminal/package.md) for the Nix shell,
staged release sources, matrix and static library paths. Use fresh build
and entry directories.
The 17/11/9 build uses the [130,000-agreement proof](sparse/rs130/README.md),
[new middle and last covers](sparse/revive_l1/README.md) and first-eligible
nonces. See the [submission note](YUKON-fast11.md) and
[local replay measurements](Release1048.md#pipelined-17119).
The release terminal requires the v4 features
checked by [cpu_floor.py](terminal/cpu_floor.py). For a shortened local
AVX2 test, use `UNIFIED_CPU=v3` and checkpoint step 3. The release
packager requires the v4 marker. Both variants use eight workers.
[fast_cost.py](sparse/fast_cost.py) estimates secure search time separately
from fixed work using the [official #1053 calibration](Calibration1053.md).
Omit the last two native arguments to rebuild the step-15 witness sender
when the previous assembly is unavailable.

```bash
ps -eo pid,etime,rss,comm --sort=-rss | head
bash "$u/terminal/package-native.sh" "$out/width-native" "$out/term-matrix.packed" \
  "$out/width-entry" "$out/entry-native/prover/handoff.s" 15
bash "$u/package.sh" "$out/width-entry" "$out/candidate"
(cd "$out/candidate" && sha256sum --quiet -c SHA256SUMS)
```

The archive contains just `submissions/final`. Extract it into an empty
submission slot in a clean harness checkout, enter the Nix development
shell and run `rf-cert final` only for the selected release. Set `cert`
to that run's directory and `stream` to a new directory. Use the linked
prover for the entire replay. Wait for secure replay before checking
any files.

```bash
python3 -B "$u/audit_package.py" "$out/candidate" "$cert" --replay-binary "$cert/bin/prover"
ps -eo pid,etime,rss,comm --sort=-rss | head
python3 -B "$p/integrated/replay.py" "$cert/bin/prover" "$oracle" "$stream" \
  --steps 16 --timeout 7200 --request-lock /tmp/rf674-native.lock \
  --require-packed --seed unified-fast11 > "$stream.log" 2>&1
python3 -B "$u/audit_stream.py" "$stream" "$stream.log"
python3 -B "$u/sparse/audit_paths.py" "$stream" --fast 11
python3 -B "$u/checkpoint.py" "$cert" "$oracle" "$stream" \
  --loader "$(gcc -print-file-name=ld-linux-x86-64.so.2)"
python3 -B "$u/check_final.py" "$cert" "$oracle" "$stream" \
  --loader "$(gcc -print-file-name=ld-linux-x86-64.so.2)"
```

The replay audit compares every file against the timed and secure hashes
and checks the service totals. Use `--kind checkpoint` for the step-15
test or `--kind intermediate` for the shortened signed argument test.
The final checker verifies the badge digest and recomputes all statements.
Each of three pinned processes receives the harness warm-up and one final
proof. A fourth process checks the flipped statement, first child and
altered opening. These are local measurements. The original joint package
uses a different signature count, selected with `--baseline`.

## Matching Yukon diagnostics

After the official run, use its benchmark diagnostics ZIP and the full
commit SHA from the benchmark run. The initial validation PR commit can
change while the Git tree for the submission stays identical.

```bash
python3 -B "$u/audit_yukon.py" "$out/candidate" "$diagnostics_zip" "$benchmark_sha"
```

This reconstructs the Git tree from archive bytes, compares both official
solution records, checks the manifest, declaration, sizes, assembly and
badge hashes, then reports certification and the runtime verdict separately.
A source match and successful certification can still accompany a rejected
run. Check the verdict and the step records before recording success.

## Shared evaluation domains

[DomainPrefix.lean](DomainPrefix.lean) checks a proposed change to the
terminal domain queries against the existing proof obligations. It is a
diagnostic outside the release imports. Sharing group zero across the
first two levels already contradicts the injectivity required by
`PackedTable.missing_inj` in PackedBundle0323 at the empty log. That
injectivity supports `restrict_replace` and `uniform_projection`. Replacing
the disjoint union by one assignment to the longest prefix would address
duplicate keys, but a second obligation remains.

In PackedBundle0344, `hidden_adaptive_tail` uses `HiddenCount.elsewhere`
to keep the target polynomial fixed while refreshing the tested level.
A shared point cannot simultaneously take a new value at one level and
retain a different old value at another. A new bound would have to handle
the dependence of the target polynomial on those shared coordinates, or
prove that the particular target is invariant under their replacement.
Independent opening challenges alone do not prove this. The candidate
retains separate level tags in the encoder, verifier and extractor.

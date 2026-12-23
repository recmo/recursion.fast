# Sparse first-layer rows

The first complete offline fixture measured **40,492 proof bytes** with
1,118 terminal queries. It used the real signed intermediate from the
shortened stream and a local oracle for BEEP. See [the in-place wire
and measurements](Transport.md) for what was checked.

## Building the sparse candidate

Start in the repository Nix development shell with the staged native
sources, static glibc and matrix from [native packaging](../terminal/package.md).
Set `run` to the prior certified joint run. Use fresh output directories
for both CPU tiers and the archive. Keep `UNIFIED_WIRE=sparse` set for
both stages so the native and Lean codecs match. Packaging checks the
wire marker on each native tier. The candidate sets
`UNIFIED_BUNDLE=compact` before packaging. The intermediate sources
remain outside the archive for comparison. Set it to `1` for bundling
alone, or `0` for the unbundled development tree.

```bash
u=submissions/final/packed674/unified
w=$PWD/.lake/674work/unified
export UNIFIED_WIRE=sparse UNIFIED_BUNDLE=compact
ps -eo pid,etime,rss,comm --sort=-rss | head
bash "$u/terminal/package-native.sh" "$w/sparse-native" "$w/term-matrix.packed" "$w/sparse-entry"
bash "$u/package.sh" "$run" "$w/sparse-entry" "$w/sparse-package"
(cd "$w/sparse-package" && sha256sum --quiet -c SHA256SUMS)
```

The [staging script](assemble.py) applies the 17/12/10 opening schedule,
restores omitted row suffixes and packed nonces, specializes the verifier
dispatch, then installs the physical stack permutation. The verifier
checks the restored proof while the extractor reads the physical tape.
The inverse page map recovers the logical witness for both copies of J.
The sparse terminal uses 455,671 machine statements and the total is
1,016,406. Candidates 20 and 24 passed clean certification. A later source
revision needs a new certificate. See [the release log](../../../plan.md)
for individual measurements and pending checks.

After `rf-cert final`, set `cert` to the clean run directory. Compare every
archived Lean file with the compiled source tree, check the assembly
digests from the linker record, and check the verifier and prover hashes.
If the replay used a different path, supply its actual executable below.

```bash
python3 -B "$u/audit_package.py" "$w/sparse-package" "$cert" --replay-binary "$cert/bin/prover"
```

## Compact Lean build

1. [Prune](prune.py) unused extractor proofs from the pinned source.
   Each layer checks its own numerical bands in a separate module.
   The new grid endpoints reduce weighted evaluations from 32,840 to
   25,081. Lean still checks all six original validity and bound claims
   with the kernel. The native schedule and ticket thresholds stay fixed.
2. [Move imports](earlier.py) so terminal arithmetic can compile before the
   extractor finishes. Keep statement binding and the acceptance proof
   together at the end. Import the band and index proofs early in Solution.
3. [Schedule extractor costs](earlycost.py) after the tape and lift
   definitions become available. [Reuse the exact sizes](exactsizes.py)
   of the ordinary decoder and both lifted programs in the combined
   size proof. All three are still counted. [Derive the totals](share_cost.py)
   from the component sizes and [prove lane offsets](lane_index.py)
   before applying the decoder to avoid unfolding it during unification.
   [Use the no-output lemma](front_output.py) for cap readers and
   [state the operation list types](explicit_ops.py) explicitly.
   [Remove superseded experiment reports](prune_profiles.py) after
   checking the pinned source and the remaining references.
4. [Split the extractor frame proofs](earlyframes.py) from the later
   modules that use them. The packet proof simplifies the weight field
   before applying the projection equality. This keeps Lean from
   expanding the verifier's field arithmetic during elaboration.
5. [Coalesce adjacent matrix runs](twinruns.py) with the verified interval
   evaluator. Nonmatching runs still use the original evaluator.
   [Reorder matrix tables](locality.py) for sequential access, then
   [share repeated products](products.py) after checking that each
   slot denotes the expected group. [Factor the input calculation](carry_input.py)
   to reuse products across the 17 message lanes and reduce the
   signature and continuation sums over aligned windows.
   [Group aligned diagonals](diagonal.py) in the paired evaluator.
   [Cache the active page ranges](tensor_context.py) and [reuse plane
   and equality factors](cached_factors.py). The uncached ranges
   retain the full page calculation. [Drop unused legacy proofs](legacy_twin.py)
   while keeping the definitions needed by the combined verifier.
   [Separate independent node proofs](node_parts.py) before [optimizing
   startup](startup.py). The initialization pass buckets integer indices,
   streams the matrix check in entry order, and reuses the typed
   instance in the guards. The verifier still checks the generated table.
   [Group fixed-column runs](fixedrows.py) and [blend lanes once per
   segment group](segmented_lanes.py). [Check the top endpoint for a
   rank-one factorization](rank_bank.py) before using the smaller sum.
   The original evaluation handles all other inputs. Share [stream and
   plane reads](shared_windows.py) across rows, and [endpoint equality
   tables](endpoint_tables.py) across evaluation points.
   [Reweight the integer grid](bandcost.py) after pruning and [reuse
   the plan walker](kernel_walk.py) after splitting node proofs. These
   reduce kernel work with the same ticket parameters. [Count writes
   directly](fast_ptr.py) and [stream plan construction](materialize.py)
   to reduce startup allocations.
6. [Combine adjacent proofs](broad.py) that have the same external
   imports and differ only by a direct dependency. Check the resulting
   dependency graph before generating the submission.
7. [Bundle](bundle.py) consecutive modules with common external
   dependencies. Preserve modules referenced by private name. Run the
   source scan before creating the archive.

These staging passes change the submission sources only. Clean
certification runs on the extracted archive with the original harness.

## Earlier codec test

The command below builds a one-worker native
test in a separate directory. It requires the staged native tree used by
`../terminal/check-open.sh`, the packed terminal matrix, a signed unified
proof, and the directory containing the existing **18/13/10** terminal
proof and trace.

```sh
nix develop --command bash --noprofile --norc
sp=submissions/final/packed674/unified/sparse
w=.lake/674work/unified
ps -eo pid,etime,rss,comm --sort=-rss | head
lean -j1 -s65536 "$sp/SparsePages.lean"
bash "$sp/check.sh" "$w/sparse-prototype" "$w/term-matrix.packed" \
    "$w/signed5/proof-5.bin" "$w/terminal-live"
```

## Placement

The permutation operates on complete 4,096-word K pages. Its first part
moves the live virtual pages into a 192-page prefix.

| Virtual pages, half-open | Compact pages | Purpose |
| --- | --- | --- |
| [0,94) | [0,94) | Keccak state |
| [254,256) | [94,96) | Packed bit planes |
| [96,169) | [96,169) | Typed values |
| [170,181) | [169,180) | Typed values |
| [232,241) | [180,189) | Trace and signature |
| [248,251) | [189,192) | Signature input windows |

The other 64 pages go to [192,256) in order. The second part exchanges
page bits 4–5 with 6–7. The existing bridge rotates six address bits, so
each 16-column row now ends with four zero extension coefficients.
`SparsePages.lean` proves both inverse identities on all 256 pages,
restoration for arbitrary positive page strides, and the addresses of
those last four columns. The arithmetic proof identifies the source pages.
The native check establishes their zero contents on the fixture.

Use the same permutation on **every** low limb and every batched weight
before the bridge. The virtual sponge and typed witness can remain in
their original order. Invert the permutation after witness recovery.
The mapping preserves all addresses, including unused ones. For soundness
the extractor can invert any committed vector. The encoder checks that the
omitted bytes are zero, and the decoder always restores 64 zeros before
the verifier absorbs, hashes or folds a first-layer row.

## Earlier sequential nonce encoding

The experimental codec uses the final reserved front byte as a selector.
With selector 1, bytes 6208–6255 carry 384 bits in little-endian order for
21 nonces. Their original eight-byte fields are removed from the remaining
wire. With selector 0, the original 64-bit fields remain in place. The
encoder uses that fallback whenever one of the compact widths overflows.
The decoder rejects other selectors. Row omission is a compile-time format
choice independent of this selector. Both encodings restore the same
logical query inputs.

## Tests and limits

The real signed intermediate passed signature, virtual stack and typed
matrix checks (2,104,722 terms, 84 physical non-bit pages). All 1,048,576
K words round-tripped. A dense test weight vector including nonzero entries
on unused pages gave the same dot product before and after the permutation.
All 32,768 bridge rows and a complete 32,768-point first-layer CRT block
had the four trailing zero columns. Each restored Merkle query was checked
against the original query and local keyed oracle answer.

The 21 nonce offsets matched the ordered trace of the 43,379-byte existing
terminal fixture. Packing the nonces alone reduced that wire to 43,259
bytes and restored the original bytes exactly. The old commitment does
not have sparse rows, and the sparse encoder rejected its proof.

Separate transport tests used actual sparse CRT rows in generated buffers,
exercised the top bit of every nonce, and checked all 21 overflow cases,
invalid selectors, truncation and nonzero omitted data. With fitting nonces,
18/13/10 saves 1,272 bytes and 17/12/10 or 17/12/9 saves 1,208 bytes for
the same Merkle path lengths. Fallback costs 120 more bytes.

These deltas apply at fixed path lengths. The in-place codec used by
the sparse package preserves all direct root and high-coefficient
offsets. Its wire has no selector byte. The measured result and its
nonce bounds are documented in [Transport.md](Transport.md).

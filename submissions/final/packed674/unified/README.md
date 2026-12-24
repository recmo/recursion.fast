# Unified WHIR and unary BEEP

[Yukon accepted #1053](Release1053.md) with a 40,337-byte final proof,
28.492 seconds of timed proving and a 61.965 ms verifier median.

The [joint package](../joint/) is the two-argument baseline.
The unified implementation carries a signed checkpoint into a single
WHIR argument and replays it once in the terminal circuit.
See [release staging](#release-staging-and-badge-checks) for the
pipelined 17/11/9 build submitted as [#1053](https://github.com/Layr-Labs/recursion.fast/pull/1053).

## Handoff

Steps 1–14 use the original recursive prover. Step 15 generates the ordinary
signed leaf D, encodes the node witness for A = nodeStmt C D, and signs the
empty verifier trace. In the 15-step local timed stream the accumulated
child was 258,655 bytes and the leaf was 350,431 bytes. The step-15 proof
was 609,160 bytes (76,145 words), or 613,952 bytes signed. The signed file
had SHA-256 `e7c008733457d13bb480c76a1ea3dc367e69c28bd4072ccb38d58fb156f290a6`.
The original certified badge accepted both children and the checkpoint.
The extended Lean dispatch also accepted the signed checkpoint under its
recorded key and rejected it against the step-14 statement.
The badge rejected a wrong statement and a modified child. The embedded
accumulated proof matched step 14 byte for byte. There were
29 signatures and no refusals. The timed requests totaled 3,046.041 local
seconds. All 15 secure requests matched the timed files byte for byte,
taking 3,507.492 local seconds. The service replayed all 29 signatures
with no mismatches or refusals. Step 15 took 171.044 seconds timed and
199.412 seconds secure. This run ends at the checkpoint on a shared host.

## Intermediate argument

The version tag is `SUniWH02`. The first 952 bytes contain the tag,
A, B, vk, C, D, the new data root, 45 extension field elements and the
32-byte parameter identifier. The transcript absorbs this entire header.
Only membership in the ordered pair depends on the requested statement.

The data tree and signed-child relation occupy opposite halves of a
22-variable stack. Each initial row carries 96 tree words followed by
98 node words. The first fold takes eight variables. Two ring-switch
reductions feed one batch and one opening. The second level takes five
variables. The query counts are 27 and 20.

The checked schedule has 166,408 proof bytes and 1,585 queries. Trace
encoding costs 278,999 bytes, or 2,052 padded Keccak blocks including the
trace tag. The synthetic walk checks lengths and order with a constant oracle.
It must fail the arithmetic decision. These numbers describe the intermediate
format. No final BEEP proof size follows from them.

## Terminal cost prototype

`MeasureCircuit.lean` builds loop programs and counts expanded rows and
written base-field cells. The unified opening uses the 98 node lanes and
96 tree lanes, merges both folds with the eighth challenge, and evaluates
the batched weights at the same point. The link table has 1,192 entries.
Padding to 2,048 entries used 64,866 cells for links. Direct checks of
the fixed length and four digest words use 27,818 cells including the
Merkle links. `Packed674.Unified.directTable_spec` proves the entry property
used by the existing link proof.

| Component | Expanded rows | Written cells |
| --- | ---: | ---: |
| Tree, sponge and typed reductions | 135,049 | 134,831 |
| Direct links | 35,793 | 27,818 |
| Signature walk and precomputation | 27,511 | 19,906 |
| Shared opening and batching | 112,111 | 110,769 |
| Prototype total | 310,464 | 293,324 |
| Earlier tree and node programs together | 427,372 | 397,441 |

The baseline includes its header checks. The prototype still borrows
public and accumulator cell addresses for counting. It omits final header
wiring, statement checks, bit planes, matrix evaluation and page alignment.
These counts cannot establish a full circuit saving or a verifier time.

With 2,560 padded rows, 2,052 trace blocks and 597 signature words, dense
storage takes 584,805 words at four states or 712,805 at six. Four states
already exceed the 20-bit layout by 60,517 words. Three states leave only
3,483 words before the omitted costs. Use the 21-bit layout for the first
working proof. Revisit smaller stacks after measuring the complete layout.

## Extraction

`UnifiedCombined.lean` proves bounded execution on the contract domain for
a terminal satisfying `TerminalOk`. The mathematical extractor on that
domain is the denotation of the machine. The combined extractor
in `UnifiedCertificate.lean` handles out-of-domain inputs by recovering
the verification key from the proof header. `UnifiedFallback.lean` proves
the remaining dispatch cases and uses the real-log recovery theorem for
the unified argument. The private signed trace is used only for child
acceptance.

`UnifiedOuter.lean` instantiates the decoder and reduces the certificate
to `Wiring`. [TerminalWiring.lean](TerminalWiring.lean) connects the
single replay and signature check to the extracted child pair. The
6,208-byte front shortens the terminal decoder by 116 statements compared
with the 6,224-byte development layout. The kernel recomputes the count
in each layout.

| Machine component | Compiled statements |
| --- | ---: |
| Shared intermediate decoder including both projections | 125,742 |
| All inner decoders and guards | 560,651 |
| Common dispatch, initialization and witness-sending code | 84 |
| Terminal decoder and duplicated output | 454,013 |
| Complete extractor | 1,014,748 |
| Unused program allowance | 33,828 |

The standalone decoder has a proved affine upper bound of
242,148,429,141,830 + 2,548 times the tape length, before the dispatch
guard. The larger projection reserves 524,290 output words. The outer
node needs 112,559 words for two copies of the signed argument and the
node header at the checked lengths.

## Targeted checks

Run in the repository Nix shell. Set `run` to an existing certified joint
run with its dependency tree, `stream` to the 15-step stream directory,
and `oracle` to the built oracle executable. The native tests also require
the staged packed sources described by the parent package.

```bash
u=submissions/final/packed674/unified
python3 -B "$u/layout.py"
python3 -B "$u/package.py" "$run" .lake/674work/unified/partial --partial
bash "$u/test-checkpoint.sh" "$stream"
bash "$u/check-lean.sh" "$run" .lake/674work/unified/clean "$stream"
python3 -B "$u/checkpoint.py" "$run" "$oracle" "$stream" \
    --loader "$(gcc -print-file-name=ld-linux-x86-64.so.2)"
```

The step-15 build stops at the handoff. The release build below continues
through the combined prover and terminal circuit.

## Local test of the signed intermediate argument

In the repository development shell, set `PACKED674_STAGE` to the packed
release build and `oracle` to the built rf-oracle executable. Choose a
fresh output directory. The following test moves the checkpoint to step
four to shorten iteration. The last request uses a separate development
executable and outputs J. A final submission must instead return BEEP for F.

```bash
p=submissions/final/packed674
u=$p/unified
out=$PWD/.lake/674work/test-signed
bash "$u/build.sh" "$out/checkpoint" 4
bash "$u/build-driver.sh" "$out/driver"
python3 -B "$p/integrated/replay.py" "$out/checkpoint/prover" "$oracle" \
  "$out/stream" --steps 5 --seed unified5 --timeout 3600 \
  --request-lock /tmp/rf674-native.lock \
  --intermediate-driver "$out/driver/target/release/unified_service"
```

The timed test produced a 450,199-byte signed file with a 166,408-byte
argument and 1,585 queries. The last request took 45.299 local seconds
and used one signature, bringing the stream to eight signatures with zero
refusals. Secure replay reproduced all five files and eight signatures,
including the 61.628-second final intermediate request. Total request time
was 753.177 seconds timed and 782.419 seconds secure. These figures
exclude terminal compression. Run `CheckSigned.lean`
with the stream directory as its argument and the same Lean search path as
`check-lean.sh` to check both projections and rejection of F.

## Release staging and badge checks

Follow [native packaging](terminal/package.md) for the Nix shell,
staged release sources, matrix and static library paths. Set `run` to
the certified joint run and use fresh build and entry directories.
The 17/11/9 build uses the [130,000-agreement proof](sparse/rs130/README.md),
[new middle and last covers](sparse/revive_l1/README.md) and first-eligible
nonces. See the [submission note](YUKON-fast11.md) and
[local replay measurements](Release1048.md#pipelined-17119).
To reproduce #1048 use `fast18` and audit with `--fast 18`. The release terminal requires the v4 features
checked by [cpu_floor.py](terminal/cpu_floor.py). For a shortened local
AVX2 test, use `UNIFIED_CPU=v3` and checkpoint step 3. The release
packager requires the v4 marker. Both variants use eight workers.
[fast_cost.py](sparse/fast_cost.py) estimates secure search time separately
from fixed work using the [official #1053 calibration](Calibration1053.md).
Keep the same environment settings for the native and Lean stages.
For the earlier candidate 30 use `UNIFIED_WIRE=nine UNIFIED_SEARCH=first`
and audit its paths with `--nine --first`.
Omit the last two native arguments to rebuild the step-15 witness sender
when the previous assembly is unavailable.

The [Yukon entry](https://github.com/Layr-Labs/recursion.fast/pull/1043)
used `UNIFIED_WIRE=eleven130 UNIFIED_SEARCH=adaptive UNIFIED_CHUNKS=223
UNIFIED_UPLOAD=1` to fit the 25 MiB compressed upload limit.
This keeps the v2 and v4 recursive engines, omits the optional v4p engine
and uses the accelerated terminal on both paths. The v2 path now requires
PCLMULQDQ. Unset the flag for the full nine-file assembly bundle.
See the [submission note](YUKON.md) and [dependencies](yukon-dependencies.json).

```bash
export UNIFIED_WIRE=fast11 UNIFIED_SEARCH=first UNIFIED_BUNDLE=compact UNIFIED_PIPELINE=1
export UNIFIED_CPU=v4 UNIFIED_UPLOAD=0
ps -eo pid,etime,rss,comm --sort=-rss | head
bash "$u/terminal/package-native.sh" "$out/width-native" "$out/term-matrix.packed" \
  "$out/width-entry" "$out/entry-native/prover/handoff.s" 15
bash "$u/package.sh" "$run" "$out/width-entry" "$out/candidate"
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

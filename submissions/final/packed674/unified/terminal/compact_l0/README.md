# Compact L0 hashing

The final prover and recursive verifier use 181-byte L0 leaf queries.
The full logical row remains available to the fold and extractor.
Compact and previous proofs require their respective verifiers.

## Encoding

Keep the 256-byte stride, row arithmetic, Fiat–Shamir absorption, wire
packing and five-byte trailing header. Hash only the live prefix in the
L0 leaf query. The [tree builder](../fast11/tree.rs) checks the omitted
coefficient columns before CRT evaluation. Each column is evaluated
independently. The [opening reader](../../../tree_shared.rs) checks the
omitted bytes before truncating a copy for hashing. Other layers and
Merkle parent queries stay unchanged.

| Layout | Live bytes | Query bytes | Bytes including key | Keccak-f calls |
|---|---:|---:|---:|---:|
| Original | 256 hashed | 261 | 293 | 3 |
| [#1053](../../Release1053.md) with compact hashing | 192 | 197 | 229 | 2 |
| Current compact witness with compact hashing | 176 | 181 | 213 | 2 |

All three messages use Keccak padding. Each compact variant saves
8,388,608 permutations and respectively 512 or 640 MiB of query payload
per L0 commitment. The 17 leaf queries in the verifier trace save 1,088 or
1,360 bytes. The fixed proof layout is unchanged. The new root changes the
challenges, so nonce search time and the number of transmitted siblings can
change.

## End-to-end comparison with #1053

[Step measurements](streams.csv) cover 16 timed steps and 16 secure
replays per version on the i5-14500. Both local builds used the same
accelerated intermediate, a v3 terminal, eight pinned CPUs and the same
leaf seed. Each received fresh oracle and signing keys. The baseline uses
the accepted #1053 protocol from revision `485046b`. The candidate also
includes the subsequent compact witness and wire format from `c47e450`.
Only the synthetic runs below isolate leaf hashing.

| Measurement | #1053 local | Compact local |
|---|---:|---:|
| L0 CRT and leaf hashes | 4.432 s | 4.203 s |
| L0 search and opening | 1.813 s | 0.336 s |
| Timed step 16 | 16.935 s | 15.348 s |
| Timed stream | 1,110.137 s | 1,113.417 s |
| Secure step 16 | 27.748 s | 23.900 s |
| Secure stream | 1,112.697 s | 1,115.160 s |
| Final proof | 40,307 B | 39,471 B |
| Signed file | 179,630 B | 175,937 B |
| Time × proof bytes | 44,746,292 | 43,947,682 |

Both runs replayed 31 signatures and all 16 files byte for byte with no
mismatches or refusals. The compact trace contained 17 queries of 181 bytes
and 20 of 261 bytes. The baseline contained 37 of 261 bytes. The local
product fell 1.78%, despite a 0.30% increase in total time. The 9.37% faster
last step includes a shorter nonce search. One run per version cannot
establish an end-to-end speedup. Local requests exceed the season time
caps and these measurements do not count as Yukon scores.

The initial #1053 control used the original portable intermediate and the
same v3 terminal. Its timed and secure totals were 3,060.346 and 3,104.455
seconds. Accelerating the intermediate reduced timed wall time by 2.76×.

### Certificate and verifier checks

Both clean `rf-cert final` runs returned `ok` with no provisional reasons.
The harness linked the AVX-512 release assemblies. Each matching badge
accepted its signed AVX2 proof in three fresh processes and rejected a
statement bit flip, the first child statement and a changed opening.

| Verifier median | #1053 local | Compact local |
|---|---:|---:|
| Efficiency core 19 | 55.992 ms | 80.777 ms |
| Performance core 2 | 38.748 ms | 50.047 ms |

The compact verifier exceeded 64 ms on core 19. Core 2 passed locally,
but the [historical calibration](../../Calibration1053.md) of 1.66×
would project its median to 83.1 ms. That estimate exceeds the cap.
Only a run on the competition hardware can establish compliance. The
comparison includes the newer witness decoder and other changes since
#1053, so it cannot isolate the verifier cost of compact L0.

## Local tree measurements

[Raw samples](measurements.csv) cover the full L0 commitment, including
domain sampling, CRT preparation and evaluation, leaf hashing and all
binary parents. Each pair uses the same deterministic synthetic coefficients
and oracle key. The 192-byte case models the placement of #1053. Its
baseline uses the same pipelined 256-byte tree builder. The 176-byte case
models this checkout's five omitted field elements. The host was an Intel
Core i5-14500 with eight workers, x86-64-v2 and PCLMULQDQ. There is no
AVX-512 on this host. The Zen 4 Keccak code compiled separately.

| Layout | Session | Full median (s) | Compact median (s) | Time saved |
|---|---|---:|---:|---:|
| #1053 | 1 | 6.942 | 6.575 | 5.3% |
| #1053 | 2 | 7.931 | 7.142 | 9.9% |
| #1053 | Pooled | 7.426 | 7.013 | 5.6% |
| Current | 1 | 6.406 | 5.709 | 10.9% |
| Current | 2 | 8.395 | 8.402 | −0.1% |
| Current | Pooled | 7.318 | 6.722 | 8.1% |

Each session alternated full, compact, compact, full, full, compact.
Pooled medians use six samples per variant. Session 1 used a locally staged
kernel and session 2 rebuilt the pinned encoder from Git. Roots matched
across sessions for every input and encoding. Host load varied substantially.
These results do not measure all of step 16, signing, actual service
throughput, grinding, or the Yukon score.

## Standalone proof experiment and replay

[CompactL0.lean](experiment/CompactL0.lean) defines a reversible exchange of canonical
long and short query strings. The inverse direction matters because an
adversary can ask arbitrary short queries. The proof covers all inputs,
including repeats, and preserves the query cap, count, log lookup, ordered
replay, and random-oracle probabilities. It transports knowledge soundness
and completeness for a fixed relation with the extractor reading the
inverse-transformed log. The proof makes no claim that hashing two different
messages produces the same digest under a fixed key.

[LeafQuery.lean](experiment/LeafQuery.lean) uses the submitted heap and header
definitions. It proves the exact L0 query change, recovery of the original
256 bytes, unchanged pair queries and replay of the Merkle checker.
[Replay.lean](experiment/Replay.lean) consumes the native fixture. The timed builder
and a local adapter exercising the service branch produced identical roots
and multiproofs. Lean accepted 10,297 opening bytes and 227 queries for
17 draws including a duplicate. Changes to the first and last live bytes
and to the first and last omitted bytes failed replay. The adapter uses a local keyed oracle.

## Recursive certificate

The submission proves the recursive statement directly. The standalone
query permutation above is independent of the certificate.
[Layer.ValidRow](../../../../lean/PackedBundle0301.lean) requires each
256-byte row to equal the expansion of its payload. The verifier checks
this invariant before hashing. The [sorter](../../../../lean/BipartiteIndex.lean)
uses tag 1 for 181-byte queries, keeping tags 0 and 2 for 69 and 261 bytes.
[The tape proof](../../../../lean/PackedBundle0318.lean) shows that the
22 payload words followed by ten zero words recover all 32 logical words.
Both the [copy loop](../../../../lean/PackedBundle0318.lean) and the
[recursive row check](../../../../lean/PackedBundle0333.lean) stop loading
at the payload boundary. [Prefix lookup](../../../../lean/PackedBundle0320.lean)
expands the same bytes. This keeps the five-byte header out of the fold.

The terminal program has 456,437 instructions, 64 fewer than before.
[The exact size proof](../../../../lean/UnifiedCertificate.lean) gives 1,017,172
instructions for the complete extractor. [Solution](../../../../lean/Solution.lean)
uses the existing claim and recursive wiring.

## Reproduce

From the repository root with the organizer's Lean dependencies built,
use a fresh directory under an existing `.lake`. The two commands run
sequentially in the repository development shell.

```bash
nix develop --command bash --noprofile --norc
e=submissions/final/packed674/unified/terminal/compact_l0
bash "$e/bench/run.sh" .lake/compact-l0
bash "$e/experiment/check.sh" .lake/compact-l0
```

The check script stages the Merkle section and its byte helpers directly
from the submission. It does not run the full certificate build. The native
benchmark emits live bytes, hashed bytes, run number, seconds and the first
four root bytes in hex. The fixtures exercise both the 176-byte and 192-byte variants.

## Local AVX2 benchmark

The release terminal and dispatcher target AVX-512. The development build
uses an x86-64-v3 terminal and the pinned portable intermediate with hardware
carry-less multiplication. The older intermediate source is unavailable.
The separate [local generator](local_avx2/local_avx2.py) checks the assembly digest
and recognizes the two-bit multiplication loops by their register operations.
For matching inputs it forms the product for bits 0 through 61 using
PCLMULQDQ and executes the original final iteration for bits 62 and 63.
That iteration restores the expected scratch values and flags. Other loops
continue to use the portable implementation. The local build also expands four 32-bit entries at a time with AVX2
for the two group folds. The differential test compares all 64 output bytes
against the original routine. Pass `--loops-only` as the third argument
to `link_local.sh` to reproduce the paired run without that extra change.
The generator writes only to a new output file.

A separate one-step test with the vector group fold took 52.672 s timed
and 53.402 s secure. Its signed output matched byte for byte. The first
step took 67.677 s with the loop changes alone and 164.217 s with the
portable intermediate. These are separate draws using the same leaf.

[The differential test](local_avx2/check_avx2.py) compares the 15 non-stack integer
registers of each accelerated loop to the portable loop on zero, all-one
and 30 pseudorandom input sets. This tests instruction sequences separately
from the Lean certificate, which applies to the verifier and extractor.
The local build requires AVX2 and PCLMULQDQ. It does not change the release
CPU requirements.

Use the [normal staged sources and matrix](../package.md). For #1053,
run the terminal build in the #1053 checkout with its original staged kernel,
setting UNIFIED_WIRE=fast11 and UNIFIED_SEARCH=first. Link both variants
with the same local script and a fresh output directory for each.

```bash
p=submissions/final/packed674
t=$p/unified/terminal
here=$t/compact_l0/local_avx2
python3 -B "$here/check_avx2.py"
FINAL_ASM=accelerated UNIFIED_CPU=v3 bash "$t/build-final.sh" "$out/v3" "$matrix"
bash "$here/link_local.sh" "$out/v3/final.s" "$out/local"
taskset -c 0,2,4,6,8,10,12,13 python3 -B "$p/integrated/replay.py" \
    "$out/local/prover" "$oracle" "$out/stream" --steps 16 --timeout 7200 \
    --require-packed --seed compact-L0-ab > "$out/stream.log" 2>&1
python3 -B "$p/unified/audit_stream.py" "$out/stream" "$out/stream.log"
```

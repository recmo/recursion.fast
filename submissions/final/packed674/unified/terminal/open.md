# Single-core terminal prover

Run these commands in the repository Nix development shell after preparing
the pinned release tree and matrix in [typed.md](typed.md). The default
stage is `.lake/674work/native-agent/release`. Set `PACKED674_STAGE` to
select a different copy of the same source. The build scripts generate
files only in the specified development directories.

```bash
t=submissions/final/packed674/unified/terminal
out=$(realpath .lake/674work/unified)
signed="$out/signed5/proof-5.bin"
ps -eo pid,etime,rss,comm --sort=-rss | head
nice -n 19 bash "$t/check-open.sh" "$out/terminal-live"
flock /tmp/rf674-native.lock nice -n 19 bash "$t/check-open.sh" \
    "$out/terminal-live" "$out/term-matrix.packed" "$signed"
```

The first invocation tests nonce overflow, truncation and the exact
packing of every field against a separate Python decoder. The second
takes a signed unified argument with the embedded matching key. It checks
the signature, fills one physical stack, solves and checks the matrix,
then reduces both sponge claims and the typed claim into one opening.
The native opening reader checks the result and records the verifier's
query order. The test rechecks every answer under its own test key and
writes unsigned `terminal.bin` and `terminal.trace`. This local check does
not certify the verifier or exercise service signing for the outer proof.

## Monomial messages

The optional `monomial` feature interprets coefficient row `i` as the
coefficient of `X^i` in each lane. The CRT encoder skips the subspace
conversion. Multiplying an even lane by `X` prepends zero and retains its
last coefficient. Sample weights use powers of the evaluation point,
including the four extra terms after four folds. The recursive additive
FFT path keeps its original basis.

Run the two kernel configurations from the repository root in the Nix shell.

```bash
for feature in p17 monomial; do
    ps -eo pid,etime,rss,comm --sort=-rss | head
    cargo test --offline --manifest-path submissions/final/prover-src/Cargo.toml \
        -p r3core --features "$feature" -j2 --lib balanced_
done
```

For the packed prover, use the [pinned inputs](../../YUKON.md) and a fresh
stage. The stage carries the feature through to the separate terminal driver.

```bash
export PACKED674_STAGE="$PWD/.lake/monomial-stage"
PACKED674_MONOMIAL=1 PACKED674_PREPARE_ONLY=1 bash submissions/final/packed674/build.sh
bash "$t/check-open.sh" "$out/monomial" "$out/term-matrix.packed" "$signed"
```

The dense fixture uses the 21,736-byte fixed prefix. With the compiled
joint tree and unified modules from the development build, run the Lean
checks below. The repacked `PackedBundle0301` must precede the joint modules
on the search path.

```bash
python3 -B "$t/monomial.py" > "$out/CheckMonomial.lean"
export LEAN_PATH="$out/repacked:$out/terminal:$out:$tree/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
ps -eo pid,etime,rss,comm --sort=-rss | head
lean -j1 -s131072 "$t/Monomial.lean"
lean -j1 -s524288 --run "$out/CheckMonomial.lean" "$out/monomial"
```

[Monomial.lean](Monomial.lean) proves the shift and fold identities and
the coefficient order required by the extractor's Horner table.
[monomial.py](monomial.py) generates a development reader for the dense
opening equation. The certified assembly and Lean submission still use
the original basis. Monomial commitments change the transcript, so a
release needs a matching extractor program and end-to-end certificate.

## Wire schedule

The 840-byte logical header, 4,000-byte six-segment sponge and conjugate
batch retain their previous lengths. The new 1,872-byte typed phase
replaces the previous 1,904-byte phase. It uses 20 one-bit grinds, 20
zerocheck rounds, a triple of endpoint scalars, the wiring challenge, 21
wiring rounds and one unscaled plane evaluation. The batch absorbs this
plane with a two-bit grind, takes 31 conjugate evaluations, binds them and
draws the first batching challenge at threshold 1350901668993603 followed
by 12 further draws. The last nonce uses 20 bits on the wire.

The logical front shrinks from 7,256 to 7,224 bytes. It omits two
nonce words (one six-bit and one seven-bit field) and two scalar limbs.
The 140 remaining nonces occupy 989 bits, down from 1,002. The first
six nonce bytes sit between the marker and version. The next 6,080
bytes contain 760 data words, then 118 nonce bytes and two reserved zero
bytes. Three high padding bits are zero as well. This gives a word-aligned
6,208-byte front. The 136-byte seed group follows the packed front. It
is absorbed immediately after the logical header in transcript order.
There are 211 trace entries before opening.

All three opening levels retain their original parameters, including
four folds each, query thresholds and active blocks.

| Level | Domain size | log k | Height | Queries | Fixed end before path |
|---|---:|---:|---:|---:|---:|
| 0 | 2^23 | 15 | 23 | 18 | 7424 + 18 × 256 |
| 1 | 2^22 | 11 | 22 | 13 | 13064 + 13 × 256 |
| 2 | 9 × 2^18 | 7 | 22 | 10 | 19336 + 10 × 240 |

The fixed portion is 21,736 bytes. Three variable-length multiproofs
follow. Their lengths depend on the sampled query indices.

## Service driver

```bash
ps -eo pid,etime,rss,comm --sort=-rss | head
GLIBC_STATIC_LIB=$(dirname "$(echo /nix/store/*-glibc-*-static/lib/libc.a)") \
    nice -n 19 bash "$t/build-final.sh" "$out/terminal-driver-static" \
        "$out/term-matrix.packed"
```

The generated `target/release/unified_final` uses the checkpoint, setup,
leaf and service inputs of the unified driver. It requests one signature
for the intermediate argument and one for the final proof, checks the
returned answers and writes only the signed final file. This is a
development binary. The submission assembly is built separately.

## Development measurement

On one service-signed intermediate argument from the five-step test,
the local keyed oracle produced a 43,379-byte terminal proof. The 21,736
fixed bytes were followed by 9,851, 6,750 and 5,042 sibling bytes.
The ordered trace contained 1,162 queries and occupied 140,215 bytes
without a count prefix. The independent Python decoder reconstructed
the logical header, seed and all messages through query 211 directly
from the packed proof and compared them with the chained trace.
The result exceeds 40 KiB by 2,419 bytes. It is a single native fixture
measurement and gives no certified verifier timing.

## Lean wire and extractor geometry

`unified/repack.py` projects the new schedule and decoder from
`UnifiedCodec.lean` into the pinned joint modules. It leaves the semantic
front replacements to the package builder. The physical offsets after
the packed front decrease by 16 bytes, while the virtual transcript
after the logical front moves back by 32 bytes. The reused dense buffer
still covers 2,283 words. Its last four words are copied from the disk
range starting at 17,216 and are outside the replay spans. This preserves
the existing redirection boundary and tape layout.

The front now contributes 179 chain transitions. The extractor scans
334 targets through byte 18,232. Its table contains 335 records of four
words, including the final sentinel. The following development check
rebuilds the 16 affected modules against a compiled joint tree and tests
the resulting Lean reader against the recorded native fixture.

```bash
tree=.lake/674work/unary/joint/cert/logs/cert/run.8Srzjx1b/work/tree
bash "$t/check-repack.sh" "$tree" "$out/repack-check" "$out/terminal-live"
```

The check compares all restored slots with the virtual prefix and each
replayed target with the native chain. It checks all three commitment
roots and sample ranges, and rejects nonzero reserved bits. The overlay
isolates byte layout and replay geometry. It does not certify the new
arithmetic relation or replace a clean build.

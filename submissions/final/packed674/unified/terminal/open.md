# Terminal prover

The default 17/11/9 prover uses five Frobenius halvings and a reduced
typed matrix. The packed proof has **18,840 fixed bytes** plus the Merkle
siblings selected by the transcript.

## Build and check

Run from the repository root in the Nix development shell. Use a staged
packed kernel, a [packed matrix](typed.md) and a signed intermediate from
the [unified driver](../README.md). Set `PACKED674_STAGE` if the kernel
is outside `.lake/674work/native-agent/release`. Use a fresh output directory.

```bash
t=submissions/final/packed674/unified/terminal
out=$(realpath .lake/674work/unified)
matrix="$out/term-matrix.packed"
signed="$out/signed5/proof-5.bin"
bash "$t/check-fast11.sh" "$out/terminal-check" "$matrix" "$signed"
```

The check validates the signed intermediate, produces an unsigned outer
proof with a local oracle and replays the opening. With a matching Lean
build on `LEAN_PATH`, it also compares the first 203 queries and the
extractor tape. It writes the proof to `inplace.bin`,
the expanded representation to `terminal.bin` and the ordered oracle
transcript to `terminal.trace`. The five-step fixture produced 39,222 bytes
and 1,101 queries. Sibling lengths and nonce search times vary with the input.

Build the service driver with the same matrix.

```bash
GLIBC_STATIC_LIB=$(dirname "$(echo /nix/store/*-glibc-*-static/lib/libc.a)") \
    bash "$t/build-final.sh" "$out/terminal-driver" "$matrix"
```

The build [checks the substitution](../sparse/eliminate_equiv.rs) across
all 1,048,576 equations and embeds the reduced matrix and retained indices.
At proof time [placement](fast11/placement.rs) compacts the witness in
place, leaving 80 zero bytes per first-layer row for nonce and path data.
The bridge reads both witness and weights in the same page order.

[Batching](fast11/batch.rs) contracts the 32 conjugate evaluations into
one claim. Each round sends one right-half value before its challenge.
The front occupies 5,800 bytes. The opening prover evaluates the selected
rows directly from the message coefficients.

## Lean verification

[CompactBatch](../../../lean/CompactBatch.lean) proves the five claim
updates and final scaling step. [CompactFront](../../../lean/CompactFront.lean)
connects these checks to the restored witness. The verifier and extractor
use the same [column map](../../../lean/CompactColumns.lean).
The native build regenerates it and checks for a byte-for-byte match.
To regenerate it after changing the placement, run

```bash
python3 -B "$t/../sparse/eliminate.py" "$matrix" "$out/data"
python3 -B "$t/compact_columns.py" "$out/data" submissions/final/lean/CompactColumns.lean
```

Run `rf-cert final` from the repository root for the full certificate.
See [release staging](../README.md#release-staging-and-badge-checks) for replay.

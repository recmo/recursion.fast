# In-place sparse transport for the 17/12/10 schedule

The experimental offline prover in `stage.py` moves the physical low limbs and
all batched weights using the permutation from `layout.rs`. It keeps 17, 12
and 10 samples on the existing domains with respective ticket thresholds
20,807,050,464, 54,181,661,054 and 21,333,302,637,708. The original 40,492-byte fixture used search windows of 900, 400
and 96 million trials. The release candidate retains the first two
windows and allows up to 1,200 million trials in the last window.
After each final-layer batch it stops if the three paths together
occupy at most 20,943 bytes. The fixed part occupies 21,224 − 1,208
= 20,016 bytes, so equality gives 40,959 proof bytes. The prover
keeps the shortest eligible path found so far, breaking ties by nonce.
If a window has no qualifying ticket, the prover continues in the
same order to the first qualifying one. The stopping rule depends only
on the ordered oracle answers and prior path lengths. It does not alter
the verifier, thresholds, or number of samples.

## Wire

The logical proof has a 6,208-byte packed front and a 21,224-byte fixed
prefix including the front. The 17 first-layer rows start at 7,424.
Each has 192 transmitted data bytes and a 64-byte logical zero suffix.
Only the wire format changes. The signature covers queries on restored
rows, with 256 bytes plus the full five-byte leaf header. The logical
transcript and its nonce inputs are restored before replay.

The first suffix starts at byte 7,616. Its first 48 bytes hold 21 opening
nonces in little-endian bit order. The remaining 16 bytes, the other 16
suffixes and the original 21 eight-byte nonce fields hold the last 1,208
Merkle path bytes. To reconstruct the displaced bytes, first read all
old nonce fields in order, then the 16 remaining bytes in the first
suffix and all 16 other suffixes in order. Append those bytes to the
truncated path tail, restore all zeros and nonces, and leave all other
bytes as supplied. The decoder requires at least 21,224 physical bytes.
This format has no selector byte and no fallback layout.

The in-place encoder rejects nonzero omitted bytes, insufficient path
bytes or nonce overflow. The last condition is a native reliability
concern. Under independent uniform ticket lanes the sum over all 21
slots of `exp(-threshold * 2^width / 2^64)` is below `2^-210`.
The draw fields fit even the larger 3.6 billion, 1.6 billion and
1,200 million search windows. This estimate does not enter the Lean
soundness or completeness theorems.

## Bounded extraction

Apply `slots.py::rewrite(name, text)` after the unary front and the logical
17/12/10 schedule have been staged. The early replay program uses 2,283
word slots as before. Each omitted row suffix becomes eight constant-zero
slots and each nonce in range becomes a bounded bit read. The final draw
nonce is beyond the replay prefix. The logical proof reader restores it
from the table, and the dense replay program never reads that draw.

The input tape and the start of the log remain at their physical length.
`Chain.sparse_answers` proves that replay on the machine's reconstructed
prefix gives the same targets as replay on the logical proof. The
`SparseInput` predicate links both fronts, three roots and three high
tails. The proof of this predicate is obtained from the verifier's
`sparseCheck`. Recovery uses the logical transcript and retains the
physical input in every bounded reader. Neither log extraction nor the
resource bounds require increasing the tape length.

## Reproduction

Run in the repository Nix shell. The prover command uses the shared
native lock. Supply a separate empty output directory.

```sh
nix develop --command bash --noprofile --norc
sp=submissions/final/packed674/unified/sparse
w=$PWD/.lake/674work/unified
ps -eo pid,etime,rss,comm --sort=-rss | head
python3 -B "$sp/nonce_risk.py"
rustc --edition 2024 --test "$sp/holes.rs" -o "$w/holes-test"
"$w/holes-test"
bash "$sp/run.sh" "$w/sparse-new" "$w/term-matrix.packed" "$w/signed5/proof-5.bin"
```

The staged native test writes `terminal.bin` (logical), `inplace.bin`
(physical) and `terminal.trace` (verifier queries and answers). To pack
a pre-existing logical fixture, compile `transcode.rs` with Rust edition
2024 and run it with the fixture directory as its only argument.
The full terminal module can also be staged with
`python3 -B "$sp/stage.py" --terminal-only "$crates" "$dest"`.

For the Lean overlay, supply a compiled base work tree, the source of the
unary release, and its already compiled logical short-schedule overlay.
Set `SPARSE_BASE_PATH` to any additional Lean import directories required
by the base package. The following local invocation uses the previously
compiled unary boundary and terminal modules.

```sh
export SPARSE_BASE_PATH="$w/terminal-types/ring/grid/boundary/lean:$w/terminal:$w"
bash "$sp/check-slots.sh" "$tree" "$w/candidate4/submissions/final/lean" \
    "$w/short39" "$w/sparse-check" "$w/sparse-new"
```

## Local fixture result

Using the signed intermediate from the shorter five-step test and the
local test oracle, the native prover produced a 41,700-byte logical
argument. The three Merkle paths used 9,147, 6,567 and 4,762 bytes.
The ordered verifier trace had 1,118 queries and occupied 134,629 bytes
with per-entry length prefixes and answers. The proof took 238.77 s
wall time with four workers, including 127.49, 58.55 and 13.07 s for
the three searches and openings, and peaked at 1,704,124 KiB RSS.

The initial run self-checked the native opening reader using the
sequential codec. Transcoding the same logical argument through the
in-place encoding produced **40,492 bytes**. The staged in-place native
target also compiled. `CheckSparse.lean` matched all restored proof
bytes, 2,283 dense slots, 334 replay targets, three root and sample
ranges, and the direct-reader predicates. This is an unsigned terminal
fixture. These measurements omit the intermediate prover and real service
replay and cannot establish badge acceptance or a submission score.

## Single-buffer reader

`SparseFast.lean` proves that `Front.expand` depends only on the first
6,208 bytes, including the offset bounds on every iteration of the
variable-width body loop. Consequently `sparseCheckFast` needs only the
physical length and the direct root and high-tail comparisons. The
`sparse_checked_fast` theorem recovers the same `SparseInput` predicate
when applied to the logical proof. The actual decoder appends directly
to one preallocated buffer using `ByteArray.copySlice`. Its equivalence
theorem covers all byte arrays, including truncated inputs.

With the sparse overlay above the base on `LEAN_PATH`, run the
following from the source directory in the Nix shell. Set `out` to an
absolute build directory on `LEAN_PATH` before invoking Lean.

```sh
ps -eo pid,etime,rss,comm --sort=-rss | head
lean -j1 -s524288 -o "$out/SparseFast.olean" SparseFast.lean
lean -j1 -s524288 --run CheckSparseFast.lean "$w/sparse-new"
```

The measured fixture and ten truncations agreed with the original
decoder and guards. Over ten iterations the local Lean interpreter
averaged 2.178 ms for the original restore and guard and 0.132 ms for
the single-buffer version. These figures exclude the rest of the
verifier and are not compiled badge timings.

# Sparse first-layer rows

This is an isolated experiment. The candidate prover, its verifier and their
fixture files are unchanged. The command below builds a one-worker native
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

## Opening nonces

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

These are codec deltas. A new commitment will change challenges and path
lengths. A complete proof still requires reindexing the verifier’s weight
evaluation, adapting the bounded extractor and proving the decoder
correspondence. No measured final size or certification follows from this
test alone.

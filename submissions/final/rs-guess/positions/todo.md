# Public-position WHIR work list

**Current result** — [Three fresh AVX2 comparisons](Native.md) reached 144 pages and averaged 378 fewer bytes and a 1.18% lower local time × bytes product. Stream 4 passed full keyless replay. Production is unchanged pending verification and certification.

Work against origin/master at `e432ba4` in `submissions/final/`. Keep ARS and PRS separate. Use the AVX2 adapter for steps 1–15 and native AVX2-capable builds for step 16. Keep the existing final RRS rates, query counts and 26-window search.

## Signed comparison

- [x] Stage master and the 7/6 intermediate with heights 22/20, queries 31/20 and grinding 20/20.
- [x] Implement the 59-byte disclosure, nine continuation queries, eleven digest bindings, public Merkle routing and public evaluation coefficients.
- [x] Generate the sparse matrix and run two extra elimination passes. Check the inverse maps on three inputs per pass.
- [x] Build the 12-column terminal and an independent Rust reader for each variant. Replay a saved master proof.
- [x] Finish a fresh AVX2 prefix and compare master and trial on the same step-15 checkpoint, step-16 leaf and signing service.
- [x] Check the raw, reduced and accumulator constraints on the signed child. Record typed cells, trace and signature words, bit planes, Keccak state, padding and page count.
- [x] Regenerate the dynamic matrix using only the final proof and public oracle responses. Check equality with the prover matrix.
- [x] Replay both serialized signed outputs, check exact trace consumption and test mutations of the disclosure, proof and statement.
- [x] Report proof bytes, path counts, prover times and verifier times. Charge online matrix construction separately and in totals. Distinguish single runs from projections.
- [x] Repeat across fresh seeds and complete keyless service replay on a fresh stream.

## Integration gates

- [x] Replace online matrix generation with a native template evaluator for the 7/6 prototype.
- [x] Check the lifted selector coefficients on held-out, low-position and all-zero fixtures.
- [ ] Derive the template directly from verified circuit operations and check the 64 ms verifier cap with the compiled badge.
- [x] Prove the digest packing round trip and isolated arithmetic identities in [Checks.lean](Checks.lean).
- [x] Prove exact sequential replay, functional oracle consistency and the conditional nine-query bound in [Chain.lean](Chain.lean).
- [ ] Prove trace bindings, routing, public linear forms and both eliminations equivalent in the assembled Lean verifier.
- [ ] Prove transcript separation and account for adaptive coefficients, grinding, 128-bit knowledge soundness, completeness error, qV and extractor fuel.
- [ ] Keep the general fallback for arbitrary accepted signed children. Test fallback dispatch and prove the combined certificate before changing production assembly or declarations.
- [ ] Run the official checks and compare expected total time times final proof bytes with master. Keep projections for nine full-length columns and 128 or 97 pages separate from measured results.

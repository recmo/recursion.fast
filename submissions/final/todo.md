# Integrate odinfree’s final-proof improvements

Use [our #1291](https://github.com/Layr-Labs/recursion.fast/pull/1291) as the
integration base. Compare [odinfree’s #1327](https://github.com/Layr-Labs/recursion.fast/pull/1327)
at [007d7292](https://github.com/Layr-Labs/recursion.fast/commit/007d7292c82a94d338b9e3eb7409f4658ee6cce9)
against the common development baseline [#1271](https://github.com/Layr-Labs/recursion.fast/pull/1271).
Retain our prover pipeline, deterministic nonce selection and shared verifier arithmetic.

## 1. Reproduce the baseline and prepare paired tests

- [ ] Rebuild the #1291 configuration from development sources using the [staging guide](rs-guess/internal/README.md). Compare staged Lean, assembly and claim hashes with #1291. Explain any differences and record the commands and toolchain.
- [ ] Save representative signed inputs and baseline measurements. Alternate baseline and candidate runs on the same hardware. Record verifier medians, secure final-step time, total prover time, proof bytes and certificate build time.
- [ ] Audit the fixed transcript byte by byte. Account for padding, zeros, nonces, metadata and fallback paths. Identify savings beyond #1327 and calculate how many openings fit below 32 KiB.

Keep the official run separate from the two modeled means. Measure packing
on matched proofs and label any extrapolation to a different layout.

| Reference | Proof bytes | Evidence |
|---|---:|---|
| [#1291](https://github.com/Layr-Labs/recursion.fast/pull/1291) | 36,157 | One official stream |
| [Simplified paper proof](rs-guess/Radius.md#scope-and-cost) | 34,335.31 | Modeled mean |
| [Optimized search reference](rs-guess/FoldSearch.md) | 34,161.12 | Modeled mean |

## 2. Integrate and measure reversible packing first

- [ ] Map the 94 front fields, padding byte and 16-byte zero slot to our staged layout. Check offsets against the generated submission.
- [ ] Port the writer to our native sources. Try the 48-, 38- and 22-byte reductions in order, falling back to the full encoding. Check widths, lengths and literal zeros before selecting a tag.
- [ ] Port the matching Lean reader, verifier and extractor changes, including tape reconstruction, bounds and resource proofs. Update [the extractor generator](rs-guess/internal/extractor.py) where applicable and verify that a fresh staging run preserves the changes.
- [ ] Test all four tags, width boundaries, nonzero slots, short payloads and malformed inputs. Check exact round trips and identical verifier queries for the original and restored payloads.

- [ ] Measure tag frequencies and paired byte savings before changing verifier performance. Compare with #1327’s 44.25-byte mean over 16 local streams. Keep authentication path variation separate from encoding savings.

## 3. Benchmark verifier changes independently

Test each item against the same baseline on identical signed inputs.
Keep changes that improve paired timings reproducibly and preserve
certificate build headroom. Record regressions and skip unsuccessful ports.

- [ ] Port SpeedMatrix’s compiled coefficient patterns and specialized gathers.
- [ ] Port SparsePhi’s pattern reuse and elimination of temporary lists.
- [ ] Merge SpeedLanes4 and LoweredProjection together. Preserve our parity and conjugate sharing while testing staged reads and fused row consumption.
- [ ] Adapt SpeedRows’s machine-word cursors and whole-window bounds checks to our overlapping sums and precomputed row contributions.

## 4. Validate the combined submission

- [ ] Combine packing with the retained verifier changes and repeat the paired benchmarks. Report margins under the 64 ms verifier and 20 s secure-step limits and compare total prover time with the baseline.
- [ ] Run the Lean certificate gate and full 16-step timed and secure replay. Require byte-identical outputs between both modes for each stream.
- [ ] Update size accounting for each compatible layout and rerun the simplified and optimized holdouts. Report mean bytes, fraction below 32 KiB and search work. Avoid counting any savings twice.

## 5. Pursue 32 KiB independently of submission integration

- [ ] Use the transcript audit to test per-field nonce widths with sparse exceptions. Include metadata, fallback, verifier time and extractor cost. Compare against the reversible packing already measured.
- [ ] Test whether large [agreement matrix](rs-guess/RadiusPivot.md) rank deficiency forces a dense subfamily, low affine rank, many common roots or a lower-dimensional polynomial representation. Look for counterexamples and refine the hypotheses. Connect any proved implications to quantitative list bounds.
- [ ] Use the larger lists affordable with [extra BEEP samples](rs-guess/RadiusBEEP.md). Try conditioning on agreement patterns or selecting independent witnesses. Track lost list bits and resulting draw counts against the 45,000 / 3,180 / 230 mark targets.

Prefer a short algebraic paper proof with reusable Lean lemmas. Defer broad
schedule searches and further numerical case splits until a new bound or
encoding changes the byte budget.

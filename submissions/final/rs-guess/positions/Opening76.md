# 14/11/9 opening and parity measurements

## Certificate progress

[Opening76](Opening76.lean) continues the [shared transcript](Front76.md) after call 166. It specializes the staged TrialReader for the 12-column transport. The first fold uses 7, 8, 9 and 9 samples. The other layers use 6, 7, 8 and 9. It checks all three multipaths, hashes 224 bytes from each first-layer row including 32 restored zero bytes, recovers the nine omitted coefficients and checks the full polynomial commitment before the last path. The kernel checks that all 21 ticket thresholds match the recovered profile and that label widths round-trip through the Merkle codec.

[OpeningLog76](OpeningLog76.lean) proves the following implications for an accepting log.

* The shared driver produces a trace for the checked schedule of 120 draws and consumes the front. Initial samples are recoverable independently of the verification key.
* Acceptance requires nine terminal checks, the 1,648-byte commitment query with the disclosed tag as its answer, complete fixed-field and path consumption, and a passing equation check.
* The functional extractor restores the 144 omitted bytes at logical offset 14,408 using the log, statement and proof, or there are two distinct queries with the same digest. This disjunction leaves the probability charge for the collision event open.

[Capture76](Capture76.lean) runs the shared arithmetic, corrects the padding and known header contributions, and computes the scalar target in Lean. [CaptureLog76](CaptureLog76.lean) proves that an accepting log consumes exactly the shared events, satisfies the point dimensions and all nine checks, and ties the decoded cursor, commitment and projection equation to this computation. The generic theorem takes the dynamic matrix and projection as parameters. [ReaderLog76](ReaderLog76.lean) instantiates both and starts at the actual verifier dispatch guards. It uses the two position arrays recovered from the same acceptance log for the matrix and the opening transcript.

### Shortened projection

[Bridge76](Bridge76.lean) maps physical word pairs to slots and back. The two maps agree in both directions for every natural index. The 294,842 live pairs fill eleven columns of height 24,832 and 21,690 slots of the last column. Every live slot selects one of the first 97 polynomial entries. The inverse covers the trace, signature, partially used input rows and bit planes as well as Keccak state and typed memory.

[Project76](Project76.lean) proves that a sparse list of tower limb terms evaluates to the dense projection. The equality allows repeated addresses and gives zero to absent pairs. [Link76](Link76.lean) builds the terms for all six accumulator blocks and the four statement words using the new typed offset and parent row. [FrontWeight76](FrontWeight76.lean) connects this evaluation to the existing frontWeight on a three-block split, conditional on the supplied block challenges and low polynomial. It also recovers the sparse functional on decoded stack limbs, and proves that a correct batched claim outside mixLoss implies its original scalar claim. [OpeningTrace76Front](OpeningTrace76Front.lean) supplies the split from the actual reader. [Batch76](Batch76.lean) proves that a settled initial batch outside the loss event recovers the combined decoded value for typed words, sponge, bit planes and accumulator links. Proving settlement and bounding the joint log events remain open.

An incremental kernel replay of 52 research modules through Batch76 and Template76 took 5,249 ms. The eight checked theorem closures used only propext, Classical.choice and Quot.sound. This excludes the imported private base. [TestOpening76](TestOpening76.lean) uses a native target and projection for an isolated comparison. [TestCapture76](TestCapture76.lean) checks the native matrix challenge and compares the typed, sponge and plane contributions separately. [TestReader76](TestReader76.lean) accepts only a fixed template and signed stream files, and computes all matrix and projection contributions in Lean.

| Signed stream | Proof bytes | Calls | Recovered polynomial compared with commitment |
|---|---:|---:|---:|
| Archived | 33,763 | 982 | 1,616 bytes matched |
| Fresh | 34,087 | 993 | 1,616 bytes matched |

Both streams also passed log replay in the isolated opening test. Changing either equation input or any of five tested proof bytes caused rejection. Removing the commitment query prevented recovery.

**Open certificate work.** Prove the concrete plan matches the circuit and inverse passes. Connect the decoded stack to satisfaction of all child checks, instantiate the public WHIR domain and joint log loss argument, and verify the actual extractor machine and its fuel. None of these diagnostics certifies 128-bit knowledge soundness.

## Compiled public reader

[reader_badge76.sh](reader_badge76.sh) freezes the template, passes the reader through Gate with the fallback completeness theorem and links a diagnostic badge. [reader_bench76.py](reader_bench76.py) runs the signed files with warm-up. These measurements cover the full reader, including matrix and projection. The badge has no public extractor certificate.

| Local CPU 4 | First check in each fresh process (ms) | Median (ms) | Negative checks rejected |
|---|---|---:|---:|
| Fresh | 583.347, 776.228, 649.316 | 649.316 | 8/8 |
| Archived | 550.615, 565.573, 592.287 | 565.573 | 8/8 |

The old lookup closures rebuilt tables on demand and took over 322 seconds per check. Storing both built tables directly in the array eliminated this repeated work. Local startup took 8.44–9.48 seconds. The public reader remains well above the 64 ms target locally. The private calibration below does not establish a Yukon time for this implementation.

```bash
bash "$src/reader_badge76.sh" "$org" "$tree" "$loader" "$out" "$overlay" "$template"
taskset -c 4 python3 -B "$src/reader_bench76.py" "$loader" "$out/badge/verify" "$fresh" "$archive"
```

## Parity on the private badge

[ParityLanes76](ParityLanes76.lean) packs six segments once per tile. The replacement splits each ordinary 25-row segment into 13 and 12 rows, precomputes the coefficient tables and uses six column dot products. It retains the bottom carry segment and exceptional cases. The Lean proofs connect the new evaluator to the same lane and gather functions. [parity_stage.py](parity_stage.py) changes only the experimental LoweredProjection overlay. Production is unchanged.

Both experimental private builds passed the organiser Gate against the staged private imports. These are incremental builds. The full harness and independent comparator were not rerun. The signed control file was the same 35,830-byte private proof for every check. Each CPU ran three fresh processes per build in paired order with a warm-up, one first check, 15 repeats and two rejection tests per process. All expectations passed.

The first version regressed on CPU 4. In a separate paired comparison its medians were 77.546 vs 37.021 ms on first checks and 67.116 vs 34.091 ms on repeats. The profiler attributed 21.84% of samples to tinyKernel. Moving table construction outside the coefficient closure and materializing all six values resolved that regression.

| CPU | Build | First checks in ms | First median | Repeat median | Estimated Yukon first median |
|---|---|---|---:|---:|---:|
| 4 | Control | 36.752, 36.741, 46.194 | 36.752 | 34.376 | 56.95–57.04 |
| 4 | Revised parity | 38.343, 36.328, 38.600 | 38.343 | 35.317 | 59.41–59.51 |
| 19 | Control | 67.410, 54.825, 55.044 | 55.044 | 52.744 | 55.20–55.29 |
| 19 | Revised parity | 66.720, 54.735, 54.700 | 54.735 | 52.567 | 54.89–54.98 |

The projection uses the [two historical private references](Release76.md). The ranges reflect calibration ratios alone. They exclude run-to-run variance. An earlier control batch projected as high as 65.04 ms. The current comparison does not establish a reliable 55 ms result. Retain the control. Parity costs 4.33% on CPU 4 and saves only 0.56% on CPU 19 on first checks. Repeats show the same signs at +2.74% and −0.33%.

### What to optimize next

In 5,303 CPU 4 samples of the revised badge, dotGFArrUGo accounted for 15.92%, evalGroup2LUGo 5.34%, RowSpeed.right 3.05%, SpeedMatrix.execute 2.98%, and allocation and free together 5.42%. The control's rowLoop disappeared, while the dot-product share rose from about 9%. Reducing the number of products by 19% within the old row loop did not pay for the additional reductions, data movement and calls across the whole verifier.

[dot_probe76.py](dot_probe76.py) tested moving the four bit masks per word out of that loop. The generator uses the staged Lean loop, checks the replacement word expressions by definitional equality and returns the six accumulators before the common final reduction. Each cell below is the median of nine alternating batches of 160,000 calls, in ms. Packing is outside the measurement.

| CPU | Dot length | Original | Pre-mask left | Pre-mask both |
|---|---:|---:|---:|---:|
| 4 | 12 | 38.02 | 45.49 | 57.71 |
| 4 | 13 | 43.02 | 50.42 | 63.99 |
| 19 | 12 | 106.06 | 133.24 | 153.62 |
| 19 | 13 | 114.54 | 140.60 | 166.36 |

All six tested lengths (5, 12, 13, 16, 25 and 64) agreed on checksums and regressed with pre-masking. Each masked factor grows from 48 to 192 bytes. Avoid this expansion even for the repeatedly used weights.

From the revised CPU 4 projection of 59.51 ms, reaching 55 ms requires about 7.6% less total time, or roughly 48% less dot-loop time if nothing else changes. The two public fixtures each gave 32 distinct vectors of 16 carry message weights at the 32 bottom endpoints. A whole-vector cache would have had zero hits within either proof. This checks the public fixtures only. A remaining experiment on the control would measure sharing partial products across the 17 sliding windows while leaving the per-endpoint plane dot unchanged.

## Reproduction

Use the development shell, the staged private entry, and the same AVX2 native prover as [Release76](Release76.md). Set src to this directory. Run the tests from the stream parent with the incremental kernel directory first on LEAN_PATH. The Rust executable and setup must match the signed proof.

```bash
export PACKET76=stream/timed16-public14/proof.bin CAPTURE76="$PWD/fresh"
export EQUATION76="${CAPTURE76}eq"
python3 -B "$src/capture_fixture76.py" "$PWD/r14" "$PWD/diagnostic14" \
  "$PWD/stream/timed16-public14" "$setup" "$CAPTURE76"
lean -j1 -s524288 "$src/TestOpening76.lean"
lean -j1 -s524288 "$src/TestCapture76.lean"
lean -j1 -s524288 --run "$src/../RadiusReplay.lean" Initial76 Front76 Transcript76 \
  Transport76 Opening76 OpeningLog76 Capture76 CaptureLog76 Bridge76 Project76 \
  Link76 FrontWeight76 Parity76 ParityLanes76
python3 "$src/dot_probe76.py" "$tree/submission" > Probe.lean
lean -j1 -c Probe.c Probe.lean
leanc -O3 -march=x86-64-v3 Probe.c -o probe
for cpu in 4 19; do taskset -c "$cpu" ./probe; done
```

For the private comparison, run from the repository root with absolute paths. The loader must run both the organiser's Gate and the resulting badge. The script reuses the control's organiser objects only after comparing the generated link modules.

```bash
bash "$src/parity_badge.sh" "$org" "$tree" "$loader" "$out"
for cpu in 4 19; do
  taskset -c "$cpu" python3 -B "$src/parity_bench.py" "$loader" "$stream" \
    "$tree/badge/.lake/build/bin/verify" "$out/badge/verify"
done
taskset -c 4 python3 "$src/profile76.py" "$loader" "$out/badge/verify" "$stream"
```

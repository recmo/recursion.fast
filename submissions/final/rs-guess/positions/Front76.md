# 14/11/9 reader and verifier profile

This records the earlier transcript boundary. See [the full opening tests and revised parity timings](Opening76.md) for subsequent results.

## What the Lean proofs cover

[Initial76](Initial76.lean) starts after the eleven public-position and seed calls. It checks the 23-bit nonce and fractional threshold, then reads 34 chained answers. The seven samples and pending targets are recoverable from the statement, proof and log without the verification key. The sequential theorem describes the effect on a trace with an arbitrary suffix.

[Front76](Front76.lean) gives an independent log recovery result for the next 34 challenges. [Transcript76](Transcript76.lean) instead uses the existing shared driver for the entire sumcheck transcript, including these 34 challenges. It checks the final fractional threshold. The two readers overlap.

[Transport76](Transport76.lean) reconstructs the relocated path tail, recovery tag, 21 packed nonces and 14 zero suffixes. The last nine rows have 240 bytes each. The logical path offset is 17,168. Only the data starting at offset 3,864 is used from this buffer. The front is expanded separately. The theorem `Transport.decoded` reduces log acceptance to successful decoding, key-independent initial recovery and acceptance by the shared driver with the supplied continuation.

The tests run through call 166 on the 33,763-byte and 34,087-byte 14/11/9 signed packets. They check exact trace consumption, log replay, mutations and all sample fields. A separate Rust fixture generated from the staged terminal files matched the tag, expanded reductions and body byte for byte. Both live packets used mode 2. Synthetic tests cover mode preferences. Modes 2 and 3 share nonce widths but differ by 16 relocated bytes. The tests do not establish equivalence for all byte strings.

Still open are the opening equations, recovered final field, multipaths, shared arithmetic, dynamic matrix and projection, joint log potential and extractor machine with resource bounds. The continuation used for testing stops at the transcript boundary. It cannot certify or verify an entire proof. The general fallback remains unchanged.

### Reproduce

Use the staged kernel directory first on LEAN_PATH as in [Proof76](Proof76.md). Run from the stream parent, with src pointing to this directory and terminal pointing to the generated 14/11/9 Rust terminal directory.

```bash
mkdir -p fixture76
cp "$terminal"/{front,packing,wire,compact_wire}.rs "$src/transport_fixture.rs" fixture76/
rustc --edition 2024 -Ctarget-cpu=x86-64-v3 fixture76/transport_fixture.rs -o fixture76/fixture
export PACKET76=stream/timed16-public14/proof.bin TRANSPORT76="$PWD/fixture76/new"
fixture76/fixture "$PACKET76" "$TRANSPORT76"
lean -j1 -s524288 "$src/TestFront76.lean"
lean -j1 -s524288 --run "$src/../RadiusReplay.lean" Initial76 Front76 Transcript76 Transport76 Parity76
```

## Verifier timing

The only Gate-built badge profiled here is the accelerated **private** control. Its fresh-process calibration spans 58.23–65.04 ms on Yukon, or 69.56 ms using the generic multiplier. See [Release76](Release76.md). No public verifier timing is available.

Two local CPU 4 profiles each used 150 accepted warm repeats after excluding startup and the first check. Samples came from a 1 ms CPU timer and are approximate. They measure steady-state CPU shares, with no official timing significance.

| Routine | 5,259 samples | 5,137 samples |
|---|---:|---:|
| dotGFArrUGo | 9.72% | 8.84% |
| rowLoop | 9.32% | 9.81% |
| evalGroup2LUGo | 4.94% | 5.14% |
| SpeedMatrix.execute | 3.08% | 2.92% |
| allocation and free combined | 5.63% | 5.53% |

[Parity76](Parity76.lean) proves that a segment with 25 lanes can be evaluated as six dot products. Grouping by parity moves the six shared coefficients outside the row sum. This changes 25 × 4 field products to 25 × 3 + 6 = 81. To benchmark it in the badge, prepack tile columns by parity once and share the two prepared weight arrays across segments. The current algebraic prototype rebuilds arrays. It is outside production. If rowLoop cost scaled exactly with product count, the overall saving would be about 1.8%.

A separate native diagnostic compared the 16-product low-word multiply with a nine-product decomposition. Both agreed on two million random input pairs and 36 edge cases. Median ns per multiply over 21 alternating batches of 4,194,304 operations were 3.495 vs 4.746 on CPU 4 and 5.215 vs 7.780 on CPU 19. Retain the current implementation. These are isolated compiler results, not Lean timings.

I used 55 ms as a planning target. From 65.04 ms it requires 15.4% less time. Halving the time of both leading loops would project to about 58.9 ms. Even halving all three leading loops would give about 57.3 ms. Measure repeated evaluation of the same prepared factors across groups and allocations in matrix execution next. A 55 ms prediction needs additional measured savings and a public badge before it is credible.

```bash
taskset -c 4 python3 "$src/profile76.py" "$loader" "$badge" "$PWD/stream"
g++ -std=c++20 -O3 -march=x86-64-v3 -fno-tree-vectorize "$src/verify_mul76.cpp" -o mul76
for cpu in 4 19; do taskset -c "$cpu" ./mul76; done
```

The profiler runs a local diagnostic process only. Keep the sampler out of official runs.

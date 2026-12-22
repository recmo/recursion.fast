# ArthurOstapenko’s #674 under a 15-second request target

For the smallest candidate see [four-way packing and the domain sweep](AGGRESSIVE.md).

See the [frontier check](FRONTIER.md) for updated grind requirements, graded L0 openings and the comparison with #901.

**Keep the packed first terminal commitment. Test affine BEEP on the last two commitments at heights 22 and 21.** At 22/14/10 openings the estimated mean is **49,626 B** with 32-byte siblings, down 5,443 B from the matched 55,069 B model. The same geometry with 22/15/11 gives 51,132 B and easier list bounds. Both have a credible route to the time target. Neither has a certificate or an end-to-end timing yet.

## Which record and which run

I sorted the 464 accepted [Yukon submissions](https://api.yukon.org/api/benchmarks/890ac3a9-1aea-4ee5-9320-987aaa7072e3/submissions) by the third score, excluding recmo. The previous minimum is [ArthurOstapenko #674](https://github.com/Layr-Labs/recursion.fast/pull/674), commit [ce3abc65](https://github.com/Layr-Labs/recursion.fast/tree/ce3abc6515a8e818858b22dbd99c5a7c0316f843/submissions/final). Its [Yukon diagnostics](https://github.com/Layr-Labs/recursion.fast/actions/runs/50160430092/artifacts/17171756833) record 48,041 B and 24.327 s, with 31 signatures replayed, no refusals and no mismatches. The leaderboard adds 6,916 B for the old log cap, giving **54,957 B**. The submitter’s 47,455 B and 13.8945 s describe a different run. #674 selects logCapBits = 96. A current entry needs a fresh proof at 120, even though its parameter file has a second branch.

The minimum **native** competitor is [carni-ships #868](https://github.com/Layr-Labs/recursion.fast/pull/868), [f7f8db25](https://github.com/Layr-Labs/recursion.fast/tree/f7f8db2568befc4cd9e1766529b8cec8409f9d73/submissions/final), at 57,188 B. Its [official diagnostics](https://github.com/Layr-Labs/recursion.fast/actions/runs/50823418182/artifacts/17448599261) give 5.108 s timed total, 0.915/4.700 s timed/secure final, and 59.622 ms verification. Its intermediate proof combines a fresh leaf with the preceding proof at heights 20/18/17, inverse rates 8/32/256, folds 5/4/4 and draws 74/45/29. Its terminal heights are 23/22/22, inverse rates 128/1024/16384, folds 6/4/4 and draws 30/21/16. It sends 188/256/240 B per opened row. The remainder of this review uses #674 exclusively as the baseline.

## Actual hierarchy and cost

There are **16 Leaf4 proofs, 14 Pure4 proofs and one terminal proof**. Step 1 emits Leaf4. Step 2 proves a second Leaf4 and joins two signed leaves using Pure4. Steps 3–15 each make a Leaf4 and join it with the running Pure4. Step 16 makes Leaf4 and joins it with Pure4 from step 15 using 1-SP. The numeral 4 refers to Merkle arity. The statements remain binary. There are 63 code commitments across 31 proofs.

| Official EPYC 9R14 phase | Timed s | Secure s | Proof B | Timed share |
|---|---:|---:|---:|---:|
| Step 1 | 0.691 | 2.517 | 129,448 | 2.8% |
| Steps 2–15, mean per step | 1.306 | 4.951 | 95,800 | 75.1% together |
| Step 16 | 5.357 | 13.695 | 48,041 | 22.0% |
| Stream | 24.327 | 85.520 | | 100% |

[All 32 official step pairs](yukon.csv) come from the two evaluation.json files. Using step 1 as a leaf proxy gives 0.614/2.434 s for a Pure4 join and 4.666/11.178 s for the terminal join. These differences include other per-step work. The 75% target applies to each 20 s request. Step 16 has 9.643 s timed headroom and **1.305 s secure headroom**. Intermediate secure requests peaked at 5.197 s. The last verifier already took 58.483 ms against a 48 ms planning target. Kernel replay took 587.3 s against 450 s. Any implementation needs to address both if the target covers every phase.

### Code and commitment parameters

K counts coefficients per column before affine degree growth. N counts rows. A is the certified agreement endpoint before any Merkle ambiguity allowance.

| Proof | Level | K | N | Rate | Folds | Draws | Row on wire | A |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Leaf4 | 0 | 16,384 | 2²² | 1/256 | 7 | 27 | 768 B | 264,080 |
| Pure4 | 0 | 16,384 | 2²² | 1/256 | 7 | 27 | 784 B | 264,080 |
| Both | 1 | 512 | 2²⁰ | 1/2048 | 5 | 20 | 512 B | 24,137 |
| 1-SP | 0 | 32,768 | 2²⁵ | 1/1024 | 6 | 22 | 256 B | 1,055,113 |
| 1-SP | 1 | 2,048 | 2²⁴ | 1/8192 | 4 | 17 | 256 B | 188,987 |
| 1-SP | 2 | 128 | 2²⁴ | 1/131072 | 4 | 13 | 240 B | 50,397 |

**Inner proofs.** The active [Static-449 parameters and closure](https://github.com/Layr-Labs/recursion.fast/blob/ce3abc6515a8e818858b22dbd99c5a7c0316f843/submissions/final/lean/Lvm6ParamsInner4Ary.lean#L717-L878) supersede earlier variants in the same file. These are structured additive RS domains using binary coordinates in GF(2⁶⁴), with 96 or 98 live base lanes out of 128, then 32 GF(2¹²⁸) lanes. Each quaternary tree ends in 64 roots, absorbed 16 at a time. Paths have 8/7 edges and three 32-byte siblings per edge. The active word-aligned parent query is 128 bytes. The two levels use two OOD evaluations each, 16-bit fold grinding and 21/20-bit position grinding. The prover exposes seven high coefficients, commits the low part, and finishes with 517 coefficients and nine tail rounds. Openings occupy 65,152 B in Leaf4 and 65,584 B in Pure4. Traces have 1,226 and 886 queries. With 449 signature rows per child, two leaves consume 4,078/4,096 sponge rows at step 2. Later pairs consume 3,651. That **18-row step-2 margin** limits any extra trace data.

**Terminal.** [The selected shape](https://github.com/Layr-Labs/recursion.fast/blob/ce3abc6515a8e818858b22dbd99c5a7c0316f843/submissions/final/lean/Lvm6FormatP17B.lean#L28-L103) uses a 2²¹-element GF(2³²) stack. Structured subfield evaluation keeps 64 lanes at four bytes each. The two later commitments each have 16 extension lanes. All three binary trees hash 256-byte rows plus a five-byte header. Parents hash 69 bytes. Each tree has one root. Two OOD samples accompany each level. The first two groups send six and four overflow coefficients, bind the next root and the opened rows before the batching challenge. The final group sends 132 coefficients and binds them before drawing positions. There is no tail sumcheck. The last lane is recovered from the folded value, saving 16 B per L2 opening.

The [active threshold and label tables](https://github.com/Layr-Labs/recursion.fast/blob/ce3abc6515a8e818858b22dbd99c5a7c0316f843/submissions/final/lean/Lvm6Params17BS.lean#L185-L241) use 16-bit fold budgets, no OOD grind and position thresholds 3,844,540,489,950 / 7,296,648,435,604 / 11,312,189,057,057 out of 2⁶⁴. Truncation to 23–28 B raises effective agreement counts to 1,196,655 / 216,149 / 54,775. The alternative 120 branch uses 29–31 B. Changing heights or truncation requires recomputing the ambiguity allowance.

The 19,622 B packed front already contains 22 × 256 + 17 × 256 = 9,984 B of bound leaves. That leaves **9,638 B** independent of those rows. The official raw proof has 3,120 B of last-level rows and 25,299 B of paths and framing after the front. Charging the first two levels twice would substantially overstate proof size.

## Commitment profile

The linked #674 assembly matched Yukon's SHA-256 `4515737de732887840a7f47fdbb548cdc30911c76cd1d9e5e5c0eceec151c10d`. The two AVX-512 builds failed their CPU self-tests on the i5-14500. The selected v2 build exceeded 120 s on the first request. The official diagnostics have per-step times only. The table below reports **isolated local kernel medians** at #674's dimensions using the checkout's Rust kernels, three trials and eight pinned CPUs. These are not measurements inside the EPYC binary.

| Level | Structured encode s | Local leaf hashes s | Local parent hashes s | Service equivalent s | Random RS alternative, log₂ N | Random encode s |
|---|---:|---:|---:|---:|---:|---:|
| Leaf4 L0 | 0.317 | 0.797 | 0.105 | 1.256 | 21 | 3.026 |
| Pure4 L0 | 0.344 | 0.846 | 0.081 | 1.498 | 21 | 3.619 |
| Inner L1 | 0.020 | 0.105 | 0.016 | 0.267 | 20 | 0.462 |
| Terminal L0 | 0.793 | 2.651 | 1.147 | 6.063 | 22, 64 wide lanes | 5.228 |
| Terminal L1 | 0.236 | 1.402 | 0.454 | 3.031 | 22 | 1.324 |
| Terminal L2 | 0.131 | 1.142 | 0.574 | 3.031 | 21 | 0.475 |

The structured benchmark uses deferred additive encoding with a black-box sink. Hash timings use independent synthetic batches at the required lengths, without linking parent data or fusing the encoding. Random timings include point generation, preparation and scratch evaluation, excluding Merkle construction. The service column divides each population by the measured median throughput for its query width. Real scheduling, memory traffic, batching, fused hashing and CPU tiers differ. Adding columns cannot recover a measured Yukon phase time.

A complete tree build per commitment accounts for **343,931,645 calls**, 63.0% of Yukon's 545,921,851 secure queries. The inner trees account for 209,713,920 and the terminal trees for 134,217,725. These counts exclude cap absorption, grinding, signatures, transcript operations and any reconstruction. Terminal L0 consumes half the terminal tree rows. Each of L1 and L2 consumes a quarter despite their much smaller messages.

## BEEP experiments

[Affine BEEP](https://eprint.iacr.org/2026/2930) can replace the existing correlated-agreement argument with list bounds plus multiple elimination samples. The present two OOD evaluations alone do not provide beyond-Johnson bounds. The measured implementation uses multipoint evaluation at random GF(2⁶⁴) coordinates. **Start with the two extension-field levels** where a random coordinate preserves the 256-byte row. Leave the packed L0 and all 30 inner proofs unchanged in the first experiment.

| Terminal heights | Draws | Mean B | Maximum new agreement floors, L1 / L2 |
|---|---|---:|---|
| 25/24/24, structured | 22/17/13 | 55,069 | unchanged |
| 25/24/21, L2 only | 22/17/10 | 52,398 | unchanged / 813 |
| 25/22/21 | 22/15/11 | 51,132 | 22,623 / 1,677 |
| **25/22/21** | **22/14/10** | **49,626** | **15,574 / 813** |
| 25/21/20 | 22/15/10 | 49,588 | 11,302 / 397 |
| 25/22/21 | 22/13/9 | 48,111 | 10,121 / 330 |

The [model](model.py) uses full 32-byte sibling labels throughout, expected occupied binary prefixes under uniform draws, no path selection, and full 256-byte L2 rows after conversion. For each converted four-fold level it charges six initial samples, three fresh samples and 30 advice elements, less two replaced OOD answers, or **592 B extra**. It holds other fixed data constant. Nonce framing, opportunities to recover the last lane, and any extra transition data require a concrete implementation. The 55,069 B model and 54,957 B adjusted observation measure different things.

The list targets screen only the position event using 17 grind bits and the illustrative inequality `2^-17 ((A + 4 + 14)/N)^q ≤ 2^-130`. The 14-row allowance is a modeling choice for late points. The recommended floors are 7.60K and 6.35K. Decreasing both heights saves only 38 more bytes and pushes L2 to 3.10K. Prefer the easier bounds unless timing requires smaller domains. A finite list-size theorem must cover the actual random coordinates, repetitions, interleaved lanes, adversarial transcript and every affine fold. The [random puncturing literature](https://arxiv.org/abs/2304.01403) does not by itself certify these numbers. The [explicit prime-field construction](https://arxiv.org/abs/2612.20746) would require a field and circuit redesign. Folding RS symbols also widens each opening. Compare the resulting bytes before paying for that redesign.

**Budget sensitivity.** The recommended change removes 27,262,976 encoded rows and about 54.5 million tree calls. At measured local rates that represents 4.926 s of service work. The two new encoders take 1.799 s together. Add 0.072 s for 1,572,864 service coordinate queries, retaining the local generation time as a conservative extra. No credit is taken for the old encoders or shorter grinds. Starting at 13.695 s secure, at least **11.5%** of the 4.926 s saving must transfer if added costs transfer one-for-one and no other work changes. At half credit the estimate is **13.10 s**. At half credit and 1.5× added costs it is **14.04 s**. Timed step 16 would be 7.16 s charging both random encoders and no savings. These are sensitivity tests, not tail guarantees. The L2-only change is the lowest implementation scope. Check it first, then L1, and measure replay tails before increasing grinding.

**Why preserve L0.** At random 64-bit points the 64 GF(2³²) polynomials can each produce a 64-bit value. Straight evaluation doubles the row to 512 B, adding 5,632 B at 22 draws before path savings. Restricting points to GF(2³²) would need a different quantitative list and collision analysis. Repacking or a different fold schedule changes the next K. The existing packed commitment remains valuable.

**Inner opportunity.** The shared L1 is the next experiment. With 14 openings instead of 20 at height 20, a five-fold analogue of the screen with 20 grind bits needs A ≤ 4,503. Removing six paths saves 7,104 B per child proof and 10,368 B per child trace before new samples and domain queries. The extra local encoding cost is about 0.44 s per child, paid 30 times, including once in the last request. Rebuild the child verifier and repack its sponge to turn this into terminal savings. Check step 2 first. An L0 conversion at height 21 costs 3.0–3.6 s per encoding, changes quaternary cap parity and competes with the final leaf’s time budget. It is a poor first choice.

**Validation boundary.** Recheck the new list witnesses, fold and transition errors, 120-bit log-cap accounting, position draws, reconstruction, trace lengths, extractor and fuel. Measure current-contract certificate replay, verifier time and fresh secure streams. The time target and final size are estimates until those checks pass.

## Reproduction

The official [#674](https://github.com/Layr-Labs/recursion.fast/actions/runs/50160430092) and [#868](https://github.com/Layr-Labs/recursion.fast/actions/runs/50823418182) diagnostic ZIPs have SHA-256 `c79b6321768731d0e6056440cfeed6ca3691bc887c2e19850ce49f3f44b7d73d` and `19d761ed019df0593f42e1e19b7ced97ea194092be39aba89f5692bcd7294f7e`. Both solution trees matched the Git commits. [Kernel trials](kernels.csv), [additional mixed trials](mixed.csv), and [service trials](rates.csv) are included. Run from the repository root at 3d5149f in the Nix development shell. CPU numbers and compiler flags are host-specific.

```sh
d=docs/competitor-record
python3 "$d/model.py"
work=$(mktemp -d .lake/record.XXXXXXXX)
cp -r submissions/final/prover-src "$work/src"
mkdir -p "$work/src/crates/r3core/examples"
cp "$d/kernels.rs" "$work/src/crates/r3core/examples/"
RUSTFLAGS="-C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq,+vpclmulqdq" \
  cargo build --manifest-path "$work/src/Cargo.toml" -j 2 -p r3core \
  --example kernels --features p17 --release --offline --locked
export LVM_THREADS=8
cores=0,2,4,6,8,10,12,13
taskset -c "$cores" "$work/src/target/release/examples/kernels"
MIXED=1 taskset -c "$cores" "$work/src/target/release/examples/kernels"
cargo build --manifest-path service/Cargo.toml --release --locked --offline -j 2
taskset -c "$cores" python3 "$d/measure.py" service/target/release
```

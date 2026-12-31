# 14/11/9 final draws on the public 7/6 prototype

The signed final proof measured **34,514 bytes**, 1,182 bytes smaller than master at e432ba4. Step 16 took **25.86 s** locally. Keep this as an experiment. Even this favorable grinding sample exceeded the 20 s step limit, and the assembled public-position verifier still needs a certificate.

## Paired measurement

One fresh 16-leaf stream used the AVX2 prefix adapter and native eight-worker drivers. The comparison shares the first 15 signed steps, final leaf, statement, public key and oracle. The service uses distinct signing indices. The trial includes the 7/6 intermediate (22/20 heights, 31/20 queries, 20/20 grinding), public positions and two extra elimination passes from [the native experiment](Native.md). Both drivers use the release domains and 4/4/4 terminal folds. Only the trial uses 14/11/9 final draws. The difference against master includes all these changes.

| Measured quantity | Master 15/12/9 | Trial 14/11/9 |
|---|---:|---:|
| Final proof bytes | 35,696 | 34,514 |
| Signed file bytes | 161,578 | 157,946 |
| Final trace entries | 1,016 | 1,007 |
| L0 sibling bytes | 8,131 | 8,084 |
| L1 sibling bytes | 6,213 | 5,768 |
| L2 sibling bytes | 4,576 | 4,727 |
| Sibling total | 18,920 | 18,579 |
| All other proof bytes | 16,776 | 15,935 |
| Initial commitment and seed (s) | 8.379 | 7.379 |
| Search and opening across three layers (s) | 0.517 | 11.258 |
| Shared prefix (s) | 829.343 | 829.343 |
| Step 16 (s) | 17.003 | 25.861 |
| Total (s) | 846.346 | 855.204 |
| Local time × bytes (s·B) | 30,211,175 | 29,516,521 |
| Keyless step 16 (s) | 21.883 | 82.114 |
| Rust signed reader, median of three (ms) | 304.11 | 282.83 |

The local product fell 2.30%. The trial took 2.934 s to produce the signed child and 22.927 s for the terminal including dynamic matrix work and signing. The raw and reduced coefficient writes took 57.8 and 87.9 µs respectively, excluding value generation and matrix loading. A small timing wrapper around the terminal added about 3 ms, included here. The prefix also exceeds the official step limit locally. These are development results.

The trial saves 672 bytes on L0 rows (15 × 224 to 14 × 192) and 256 on L1. It adds 59 disclosure bytes, two bytes of nonce capacity and 26 bytes from the difference in front packing on this sample. That leaves 841 bytes saved before the 341-byte net multipath saving. The 144-page layout remains at 589,684 allocated words in twelve shortened columns, including 154,324 live typed words. No fold was removed.

## Replay and verification

The service reproduced all 15 prefix outputs, the master final output, the trial child and the trial final output byte for byte without the key. It recorded 33 signatures, 33 replays, 1,371,780,794 queries, zero mismatches, zero refusals and zero live connections. Keyless timings are excluded from the product.

Independent regeneration from the signed trial took 33.385 s outside the timed run. The reduced matrix matched byte for byte. Raw selectors and lifted reduced coefficients matched. The private cell counts were 242,731 → 188,718 → 163,165 → 152,278 before adding 2,046 accumulator and header cells.

Both signed readers accepted three times and rejected changes to the statement and proof body. The trial also rejected changes at either end of the disclosure. Master took 317.84, 304.11 and 301.15 ms. The trial took 282.83, 283.65 and 272.20 ms. These Rust measurements include loading setup data and do not establish the 64 ms Lean badge requirement.

## Price and security checks

[Draw14.lean](Draw14.lean) checks the integer draw inequality from [JointPrice](../JointPrice.lean), its excess-mark bound, the short-label inequalities with the inherited 1600/295 split, ticket reserve and nonce capacity. [draw14.py](draw14.py) consumes the checked schedule and cross-checks the domains, label widths and ticket calculation. The trial uses a distinct terminal seed tag `WHIR-P76-Q1`, with the same header prefix and 59-byte disclosure. Both prover and reader derive the layer batching threshold from the new draw count. The intermediate expansion still costs nine oracle calls and binds eleven digests.

| Layer | Sites | Marks including repeat allowance | Draws | Maximum ticket | Nonce bits | Actual trials | Expected trials |
|---|---:|---:|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 112,020 | 14 | 36,119,157,318 | 36 | 789,087,789 | 510,719,115 |
| L1 | 3,801,088 | 8,120 | 11 | 11,863,683,815 | 36 | 126,361,865 | 1,554,891,749 |
| L2 | 2,752,512 | 770 | 9 | 4,780,808,441,939 | 29 | 1,992,043 | 3,858,499 |

For allowance A, domain N and q draws, the ticket T must satisfy

```
T × (A × ceil(2^40 / N))^q × 2^139 ≤ 1895 × 2^(64 + 40q).
```

Both old L0 and L1 tickets fail. For each new ticket, T + 1 fails too. The nonce ranges each hold at least 44 disjoint batches of ceil(2^64/T) attempts. Under fresh independent responses this bounds the chance of exhausting any one such range by exp(−44). This covers only the three draw searches.

These checks retain the numerical 128-bit budget under the release agreement and list assumptions. They do not prove the combined knowledge-soundness theorem. The 248-bit top band uses the existing separate argument. Outstanding work includes verifying the adaptive matrix construction and transcript separation, composing the branch with arbitrary accepted signed children, and bounding all verifier paths and extraction costs. The native reader enforces 16,384 calls. A measured trace length alone cannot establish that bound for the full protocol. Production assembly, general fallback, Lean entry, claim and extractor fuel are unchanged.

## Projections

The trial stopped at the first qualifying nonce in all three layers. The first L0 search alone exceeded the release policy's 26-window budget for discretionary path selection. There were 917,441,697 trials against an expectation of 2,069,469,363. Scaling the measured search time linearly and holding the rest fixed gives **about 40 s** for step 16. This approximation ignores throughput variation and the optional path search.

[joint.paths](../joint.py) gives first-eligible mean sibling sizes of 7,957.697, 5,781.934 and 4,750.613 bytes before rounding each level. With this sample's 15,935 other bytes that predicts roughly **34,425–34,428 bytes**. This assumes the same front packing and no optional selection. The older [34,161-byte simulation](../Radius.md) used different domains, marks and column counts.

## Reproduction

Use the staged dependencies and environment in [Signed.md](Signed.md) and a fresh output directory in the repository Nix shell.

```sh
DRAWS=14-11-9 bash submissions/final/rs-guess/positions/signed.sh "$PWD/.lake/signed14"
```

Omitting DRAWS retains the previous 15/12/9 trial. The measurement reused the previously staged master, child and static templates. Restaging the new trial from the checked schedule reproduced the measured sources with only the layout test assertions changed. All seven terminal tests passed, including nonce transport at the new widths, label boundaries, domain evaluation, layout and polynomial recovery.

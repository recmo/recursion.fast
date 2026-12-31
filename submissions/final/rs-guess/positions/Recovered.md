# Recovered agreement bounds on the 144-page public-position terminal

**14/11/9 gave the smallest measured proof at 33,763 bytes.** The 15/11/9 proof was 253 bytes larger and its mandatory search has a much shorter upper tail. Both improved on the staged master driver. These results come from one local AVX2 stream on master e432ba4. The complete Lean certificate remains open.

See [accelerated verification](Speed.md) for the subsequent comparison using these same signed files.
The [cost-aware selector](NonceCost.md) now defaults to 0.7 bytes per window. Set `NONCE_PRICE=0` to reproduce the original selection policy used below.

## Measured timed stream

| Metric | Master 15/12/9 | Recovered 14/11/9 | Recovered 15/11/9 |
|---|---:|---:|---:|
| Final proof bytes | 35,773 | 33,763 | 34,016 |
| Change in bytes | — | −2,010 (−5.62%) | −1,757 (−4.91%) |
| Signed file bytes | 161,982 | 154,408 | 155,319 |
| Final trace entries | 1,019 | 982 | 985 |
| Sibling bytes L0 | 8,274 | 7,827 | 7,796 |
| Sibling bytes L1 | 6,089 | 5,466 | 5,675 |
| Sibling bytes L2 | 4,634 | 4,489 | 4,372 |
| All siblings | 18,997 | 17,782 | 17,843 |
| All other proof bytes | 16,776 | 15,981 | 16,173 |
| Initial commitment and seed (s) | 8.147 | 6.484 | 7.039 |
| Search and open (s) | 0.435 | 0.446 | 0.475 |
| Common steps 1–15 (s) | 821.290 | 821.290 | 821.290 |
| Step 16 (s) | 16.590 | 14.916 | 15.488 |
| Stream (s) | 837.880 | 836.206 | 836.778 |
| Local time × bytes (s·B) | 29,973,483 | 28,232,831 | 28,463,857 |
| Change in product | — | −5.81% | −5.04% |
| Keyless step 16 (s) | 22.755 | 20.126 | 19.659 |
| Median signed Rust reader (ms) | 308.30 | 292.26 | 290.54 |

All three used the same signed step-15 checkpoint, last input, statement, public key and oracle. The run used the repository's AVX2 adapter and eight-worker native terminal drivers, in the order shown. The master control, child driver, setup and templates were reused from the [previous signed experiment](Draw14.md). Both candidates include the same 2.902 s to generate the signed 7/6 child, charged once in each total, plus 12.013 s or 12.586 s for the terminal process including a timing wrapper. Step 16 includes online matrix computation, checks and signing. The raw/reduced coefficient writes alone took 55.5/86.5 µs and 63.9/90.0 µs.

The three optimizations are intermediate FFT RS WHIR with 7/6 folds (22/20 heights, 31/20 queries, 20/20 grinding), public positions and two additional elimination passes. The [native evaluator](Native.md) still occupies 589,684 allocated words in 144 pages and uses twelve shortened columns. RRS uses 4/4/4 folds. Against master, 14/11/9 saved 795 non-path bytes and 1,215 path bytes. Between candidates, dropping an L0 opening saved 192 row bytes and the sampled paths saved a further 61 bytes. The domain sizes, positions and label widths all affect the multipath lengths.

These are local measurements. The common prefix exceeded the 20 s step limit here. Staging and checks overlapped some prefix steps. All step-16 drivers ran sequentially after staging finished. No official timing or acceptance is claimed.

## Keyless replay

The service reproduced all 15 prefix outputs, the master terminal, the trial child and both recovered terminals byte for byte. It recorded 34 signatures and 34 replays, with zero refusals, mismatches or live connections. Keyless timings are excluded from the product. Both trials include the same 4.557 s keyless child. The 14-draw variant exceeded the local 20 s budget by 126 ms and the 15-draw variant had 341 ms to spare. One run cannot establish reliable compliance.

## Independent checks

The three readers accepted three times each. The master reader took 318.88, 285.84 and 308.30 ms. The 14-draw reader took 292.26, 281.11 and 296.45 ms, and the 15-draw reader took 281.14, 290.54 and 296.98 ms. They include loading setup data and checking the signature. The official 64 ms Lean badge limit remains unverified.

All three readers rejected changes to the proof body and statement. Both trial readers rejected mutations at each end of the disclosure and rejected each other's proof. All seven terminal tests passed for each distinct binary's source. During staging, Cargo initially reused the 14-draw build. Rebuilding before the timed comparison produced distinct binaries. The build script now refreshes each staged crate and checks its embedded domain tag.

The signed child has 161,872 proof bytes and 1,624 trace entries. Both candidates disclosed the same positions. Regenerating the reference matrix from the disclosure and signed answers took 34.68 s outside the timed run. The reduced matrix matched byte for byte. Raw selectors and lifted reduced coefficients matched. There were 242,731 raw private cells, 188,718 after release elimination and 163,165 then 152,278 after the extra passes. Adding 2,046 accumulator and header cells gives 154,324 live typed words.

## Recovered parameters and checks

| Layer | Sites | Degree below | Marks | List cap | Live probes | Seed price | Fold cuts |
|---|---:|---:|---:|---:|---|---:|---|
| L0 | 12,582,912 | 24,838 | 69,000 | 2⁸⁰ | 7/8/9/9 | 57,318 | 1/1/1/171,977 |
| L1 | 6,029,312 | 1,556 | 6,000 | 2⁷⁷ | 6/7/8/9 | 1,149 | 1,188/1,280/1,380/1,486 |
| L2 | 2,490,368 | 101 | 590 | 2⁷⁶ | 6/7/8/9 | 20 | 13/19/27/40 |

The [recovered theorem](../RadiusRecovered.md) requires a uniform array at each layer and distinct points on the retained subdomain. The prover derives sites from four disjoint 64-bit lanes of each domain answer, with no collision resampling. The list argument permits the received word and distinct subdomain to depend on the sites. The repeated-site allowance is 20. The checked domain arithmetic uses the more conservative original recovered allowance of 1,309 × 2⁻²⁸⁰, plus three repeat events at 2⁻²⁶⁴ each. This fits master's joint-domain budget. The large generated list proof was taken from the recorded master results and was not rebuilt in this experiment.

[RecoveredProbes.lean](RecoveredProbes.lean) checks the three schedules against the actual packed ProbePath mass and reserve, including the conflict term, and applies the repeat-count lemma. [Recovered.lean](Recovered.lean) checks the integer draw prices including 40-bit reduction bias, the 1600/295 short-label split, retroactive charges, nonce space and query arithmetic. Each draw ticket is maximal under the 1895 × 2⁻¹³⁹ draw allowance. The 248-bit top band uses the separate release argument.

| Layer | Ticket for 14/11/9 | Ticket for 15/11/9 |
|---|---:|---:|
| L0 | 2,246,984,172,101 | 409,640,515,707,226 |
| L1 | 51,017,411,029,865 | 51,017,411,029,865 |
| L2 | 15,803,743,557,004 | 15,803,743,557,004 |

[recovered.py](recovered.py) consumes the checked schedule, cross-checks the native parameters against the search model and retrains the optional search using a 26-window horizon for both variants. Each has a separate seed tag, `WHIR-P76-R14` or `WHIR-P76-R15`, followed by the logical header prefix and the 59-byte disclosure. The larger initial sample count adds five oracle calls at the seed, moves the initial reduction boundary by 16 bytes and shifts the L0 opening rows by 48 bytes. Both schedules pack 21 nonces into 384 bits with room for at least 80 expected waiting times per field plus 26 discretionary windows on each draw field.

The query count calculation allows 289 fixed calls, including the nine continuation calls, then one point, one leaf and at most one parent per depth per draw. That gives upper estimates of 1,144 and 1,170, within qV = 16,384. [audit_recovered.py](audit_recovered.py) checks the signed child bindings, transcript tags, nonce thresholds, positions, tree indices, sibling costs and trace exhaustion on both files.

These checks preserve the local numerical 128-bit allocations under the stated assumptions. They do not establish end-to-end knowledge soundness. The remaining work includes connecting the generated list result to the adaptive verifier, proving the dynamic matrix and elimination equivalences, proving transcript separation and query bounds on every path, composing the general fallback and verifying extractor decoding and fuel. Production dispatch, fallback, claim, assembly and Lean submission are unchanged.

## Projections

These are independent holdouts using the trained selectors. The simulation includes the mandatory BEEP, draw and switching searches and optional windows. It excludes unrelated front work. The projected sizes hold the measured non-path bytes constant, so variation in front packing is outside the model.

| Model quantity | 14/11/9 | 15/11/9 |
|---|---:|---:|
| Expected mandatory trials | 10,183,024 | 2,018,499 |
| Probability mandatory work exceeds 28.3M trials | 4.10% | 6.65 × 10⁻¹¹ |
| Simulated streams | 8,192 | 8,192 |
| Mean first-eligible sibling bytes | 18,625 | 19,224 |
| Mean selected sibling bytes | 18,133 | 18,197 |
| Standard deviation of selected sibling bytes | 259 | 184 |
| Projected mean proof bytes | 34,114 | 34,370 |
| Mean trials including optional windows | 28.20M | 27.81M |
| p99 trials including optional windows | 39.63M | 28.31M |

Both real samples had about 350 fewer sibling bytes than their modeled means. The 28.3M screen is a research work budget, distinct from both nonce exhaustion and the harness wall-clock limit. The 14-draw variant exceeds the earlier 1% risk target even before optional searches. The 15-draw variant has more opportunities to choose a cheaper multipath. No probability of missing the official time limit follows from this model.

## Reproduction

Use the staged release dependencies from [Signed.md](Signed.md) and NumPy (tested with 2.5.5) in the repository Nix shell. The comparison uses a fresh directory, leaf seeds and service keys.

```sh
DRAWS=recovered bash submissions/final/rs-guess/positions/signed.sh "$PWD/.lake/recovered-run"
```

The previous schedules remain available with `DRAWS=15-12-9` and `DRAWS=14-11-9`. The latter uses the older agreement bounds.

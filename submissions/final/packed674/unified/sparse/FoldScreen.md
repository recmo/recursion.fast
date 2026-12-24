# Balanced folds and terminal degree

Retain the [17/11/9 profile](ElevenDomain.md) with four folds at each
stage and 128 low terminal coefficients. On the tested grid, shortening
the power-of-two terminal tail to 64 saves 1,024 coefficient bytes but
increases the best first-eligible proof by 999 bytes overall. Wider
opened rows consume the saving. Even removing both extra first-stage
degrees leaves the reference draw counts unchanged.

## Reproduction

From the repository root, use a compact sparse stage before changing its
domain parameters. The script reads only the three generated
`rows/lean/PackedBandLayer{0,1,2}.lean` inputs used by
[schedule_screen.py](schedule_screen.py). It checks their layer dimensions,
agreement targets, trial logs, costs and coverage endpoints on load.

```sh
sp=submissions/final/packed674/unified/sparse
stage=.lake/674work/unified/candidate29
nix develop --command nice -n 19 python3 -B "$sp/fold_screen.py" "$stage" --samples 20000
```

Omit `--samples` for the deterministic size screen alone. Add `--all`
to print the best passing result for each fold triple. The script checks
the existing profile's raw and packed sizes, thresholds, nonce bits,
degree, ingestion charge and exact expected first-eligible size before
ranking other candidates.

## Screen results

Domain units are 262,144 positions. Fixed bytes include opened rows and
exclude siblings. The mean adds the expected sibling bytes at the first
eligible draw. The last column is the modeled 99th percentile of first-
eligible work in billions of trials, rounded up to whole oracle batches.

| Folds | Domains | Low tail | Draws | Fixed bytes | Mean bytes | p99 |
|---|---|---:|---|---:|---:|---:|
| 4/4/4 reference | 32/32/12 | 128 | 17/11/9 | 19,520 | 40,134.21 | 4.339 |
| 4/4/4 repriced | 32/28/14 | 128 | 17/11/9 | 19,520 | 40,131.30 | 7.484 |
| 5/3/4 same domains as reference | 32/32/12 | 128 | 16/11/9 | 21,008 | 41,115.91 | 4.283 |
| 5/4/3 best changed folds | 24/16/16 | 128 | 16/11/9 | 21,264 | 40,948.51 | 6.249 |
| 4/4/3 | 32/32/24 | 256 | 17/11/9 | 20,176 | 41,069.21 | 4.306 |
| 5/4/4 | 24/16/10 | 64 | 16/11/9 | 21,632 | 41,132.88 | 6.237 |
| 5/4/5 | 24/16/6 | 32 | 16/11/9 | 23,680 | 42,972.72 | 6.237 |

Each fold count ranges from 2 through 6, giving 125 triples and terminal
low lengths from 2 through 8,192. The per-layer domain grids are
(16, 20, 24, 28, 32), (12, 16, 20, 24, 28, 32) and
(6, 8, 10, 12, 14, 16, 24, 32). The script requires alignment of both the
domain and its deep leaf count to eight CRT blocks, searches 5–24 draws
and discards dominated layer choices. In both the reference-domain and
grid runs, 100 triples yield a numerical candidate. Only five of the
100 size winners in each run also satisfy the existing seed and collision
inequalities, ingestion proxy, raw group limit and digest allocation.
This secondary filter checks the selected winners only. In particular,
16 rows at five first-layer folds require 8,192 raw bytes, above the
5,376-byte row bound used in the existing proofs.

## Cost identities and assumptions

The 21-bit stack packs four subfield limbs per extension coefficient.
For fold counts fᵢ the low lengths are kᵢ = 2^(19 − Σⱼ≤ᵢ fⱼ).
The screen models degree dᵢ = kᵢ + fᵢ − 1 + 2·[i=0].
This reproduces 32,773 / 2,051 / 131. The alternative degree rule assumes
one extra high coefficient per affine fold. The extra first-layer
allowance is varied from zero through two as a sensitivity check.

For the balanced transcript, define A(f) = 6, …, 5+f, the active advice
counts. With three caps the non-row wire bytes are

```text
6208 + 48 + 3·32 + 16·(3 + k₂ + Σᵢ (fᵢ + 4fᵢ + max A(fᵢ) + Σ A(fᵢ))).
```

The field counts cover three bridge answers, the terminal low tail,
high coefficients, four sumcheck entries per fold, new sample answers
and advice. This gives 11,280 bytes at 4/4/4. Raw rows have 16·2^f
bytes. We assume a quarter of the first row can be omitted and the final
row saves one field via its unit coefficient. Repeated positions still
transmit rows. The reference wire also follows independently from
20,728 raw bytes minus 17·64 sparse bytes minus (21·8 − 48) nonce bytes.
[first_eligible.py](first_eligible.py) computes the exact sibling mean
under independent uniform 40-bit words, including repeated positions,
multiply-shift bias and the ragged binary heap.

The numerical model reuses the compact mixture cells, list bits
(65, 66, 70) and powers (7, 4, 3). It recomputes fees for dimension
dᵢ+1, searches for agreement m by binary search and rechecks the integer
inequalities with the largest retained count for that proposal. The
reference instead uses the implemented agreements and retained counts.
For domain n, draw count q and mask allowance M, the threshold is

```text
bad = (m + M + 20) · ceil(2^40 / n)
t = min(POOL_CAP, floor(1895 · 2^(40q−75) / bad^q)).
```

Outside the current digest allocation the optimistic screen assumes
additional draw digests are available. It reserves 106 total bits for
draws with each width sufficient for at least 140·2^64/t trials,
assuming all other nonces still fit in 278 bits. The ingestion estimate
uses the current coefficients with quota dᵢ+1+2fᵢ. Only the reference
charge of 19,541,757,304,132 steps is checked against the implemented
shape. The 20-second request screen assumes 40 fixed local seconds and
62/55 ns per trial with 0.021/0.035 timed/secure projection factors.
The independent geometric waiting times include complete 2^18-trial
batches. These assumptions allow about 9.66 billion trials at p99.

## Could a 96-coefficient terminal tail help?

The current sparse layout has 192 live pages of 256. Hypothetically
move the zeros from lane suffixes to high coefficients. Reserving z
omitted lanes per first-layer row gives a low tail of
ceil(128·12/(16−z)), with preceding lows 256 and 16 times that length.
Keep the padded CRT alignment. For z = 0, 1, 2, 3, 4 the best screened
means are 39,945.00, 40,315.74, 40,155.74, 40,259.30 and 40,131.30 bytes.

The best dense case uses 24,576 / 1,536 / 96 lows, domains 32/28/14
and 16/11/9 draws. Its 19,840 fixed bytes include 256 bytes per first
row. The slow first threshold of 9,568,446,696 drives first-eligible p99
to 9.424 billion trials. On unchanged domains the screen requires
16/11/10 and averages 40,682.36 bytes.

For a sensitivity check, four independent sets of 20,000 sampled sibling
lengths per layer feed the shared-budget policy in
[nine_adaptive.py](nine_adaptive.py), with 223 chunks of 128 batches each
and an overrun penalty of 1,000 bytes per billion trials. The reference
estimates span 39,454–39,464 bytes and the dense case 39,340–39,349.
The sampled fallback probability rises from about 0.54% to 2.86%.
The dense p99.9 is 13.86 billion trials versus 8.89 billion, projecting
to about 28.1 secure seconds versus 18.5 under the screening model.
The ranges describe four runs, without statistical coverage guarantees.

Only the reference has matching implementation and proof work. Dense
placement would need a new proof of high-coefficient zeros through all
folds, revised physical weights, nonce transport without the old empty
suffixes, an extractor and fresh security, resource and timing checks.
Changed fold counts also require recomputing the transcript, digest
allocations and advice layout. This finite numerical screen provides
no optimality or certification claim for these alternatives.

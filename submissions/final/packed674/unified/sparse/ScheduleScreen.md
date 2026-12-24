# First-eligible schedule screen

Run the standard-library Python screen on a preserved candidate 29 staging tree.

```sh
nix develop --command python3 -B submissions/final/packed674/unified/sparse/schedule_screen.py .lake/674work/unified/candidate29
```

The starting point is candidate 29 with each nonce search stopping at the first qualifying index. The old measured 40,711-byte stream used optional path selection and is a single sample. The expected sizes here average over fresh oracle answers and exclude all optional selection.

## Recommended change

Keep all three domains, the 21-bit stack, degree bounds, list witnesses, sibling widths and initial commitment. Reduce the last opening count to nine. The 17/12/9 schedule leaves the three digest expansion counts unchanged. Move the 106 bits of draw nonces from 38/36/32 to 36/34/36. The remaining fields keep their existing budgets. The sparse fixed prefix shrinks from 20,016 to 19,776 bytes.

| Layer | Degree | Domain | Domain / (degree + 1) | Agreement | List bits | Draws | Ticket threshold | Mean unbatched trials |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| First | 32,773 | 8,388,608 | 255.95 | 139,937 | 65 | 17 | 77,010,469,981 | 239.54 M |
| Middle | 2,051 | 4,194,304 | 2,044.01 | 11,748 | 66 | 12 | 200,535,640,034 | 91.99 M |
| Last | 131 | 2,359,296 | 17,873.45 | 1,089 | 70 | 9 | 37,817,565,423 | 487.78 M |

### Opening price

`PackedBundle0343.draw_cost` invokes `Issued.bounded` with an allowance of 1895 / 2^139 for a single query. The existing `total_limit` and `draw_price` first showed the stronger 512 / 2^139 estimate. The [staging pass](draw_price.py) changes only the three intermediate price constants. The final theorem and its declared bound are unchanged. Each query must fit individually, so shifting unused budget from one layer to another is unavailable.

Write `b = (agreement + delta + 20) * ceil(2^40 / domain)`, with deltas 658, 49 and 21. The first digest contributes four 40-bit positions, a 64-bit ticket and four spare bytes. Each subsequent digest contributes up to six positions. Cancelling unused bytes yields

```text
ticket * b^draws <= 1895 * 2^(40*draws - 75)
(33 * 2^51 * ticket + 4440) * 2^139 <= 1893 * 2^(8*29).
```

The second inequality is the actual full-pool bound in `PackedBundle0323.load_price`. It differs from the older depth-dependent estimate in `terminal/schedule.py`. The chosen integers satisfy both inequalities, and adding one fails the first at each layer. The screen also reconstructs the full block-by-block integer calculation. The modified Lean price section was checked over the candidate 29 dependencies, and separate Lean examples checked both numerical bounds for these three new thresholds. Full integration still needs the actual staged dispatch, wire, prover and certificate.

### Search and limits

The [screen](schedule_screen.py) enumerates domains on the 2^18 grid up to the current domain-log limits of 2^23, 2^22 and 2^22. It keeps four folds per level, 128 final low coefficients, the existing degree and pruning bounds, and the same three label-width schedules. It checks the integer seed bound, list retention and loss, agreement, collision correction, trial fees, band budgets, opening counts and both ticket inequalities. Trial logarithms and cells come from the original and compact mixture witnesses. The agreement search uses binary search as a heuristic and rechecks every returned candidate with integer arithmetic. Larger retained lists and powers 1–10 are considered. For a fixed agreement and power, the largest retained list permitted by the list inequality minimizes the fee. The retained count need not be a power of two in the arithmetic. Changing it requires adapting the concrete Lean definition.

Further reductions to 16, 11 or 8 draws at the respective layers require at least 14.11, 32.6 or 47.4 **billion** mean trials on the searched points. The 16-draw check is a counterfactual with one fewer continuation. None is a practical release choice under the runtime model below. These estimates are restricted to the searched witnesses and degree model.

Refining 17/12/9 with the native CRT block alignments of 32,768, 2,048 and 128 finds domains 8,388,608 / 3,866,624 / 2,357,760 with 35/35/36 nonce bits. It preserves the compact trial cells, agreement and list sizes, subject to repricing. It saves only another 40.67 mean bytes and raises the mean number of attempted tickets by 19%. This is a feasibility estimate. It does not certify the revised domain-log program, extraction fuel or native encoding.

| Schedule | Mean bytes | Mean trials | p95 trials | p99 trials | Projected p99 timed | Projected p99 secure |
|---|---:|---:|---:|---:|---:|---:|
| 17/12/10 original prices | 41,157.70 | 1,228 M | 3,085 M | 4,514 M | 19.90 s | 20.62 s |
| 17/12/9 unchanged domains | **40,435.84** | 820 M | 1,887 M | 2,677 M | 17.51 s | 17.22 s |
| 17/12/9 refined domains | 40,395.17 | 975 M | 2,119 M | 2,922 M | 17.83 s | 17.67 s |

[First-eligible expectations](first_eligible.py) use the exact integer distribution of 40-bit scaled draws, including repeated positions and ragged heaps. The independent random-oracle model makes ticket selection independent of the sibling cost. Work includes a complete 2^18-trial batch per successful search. The sum of three geometric batch counts uses a transient three-state transition matrix. The script cross-checks its baseline mean and quantiles against [windows.py](windows.py). Requiring a draw field to hold at least 140 mean unbatched searches bounds its overflow probability by exp(−140). The three such bounds plus the unchanged non-draw bound below 2^−210 sum to less than 2^−200. This is native reliability, separate from the knowledge and completeness theorems.

The stream-16 logs gave roughly 62 ns per timed and 53 ns per secure trial. The local timed overhead is 667.66 s after subtracting the measured three searches. **350 s secure overhead is provisional** pending the PCLMUL dispatch measurements. The original 778.15 s secure step included about 104.5 s of search work, so meeting the secure limit depends on the overhead improvement. Multiply the modeled local steps by 0.021 and 0.035 respectively for the projections. They omit changes in encoding cost, machine variability, startup and all other stream steps. No projected timing establishes an official result.

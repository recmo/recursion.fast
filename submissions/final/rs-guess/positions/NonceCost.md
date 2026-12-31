# Cost-aware nonce selection

Both recovered schedules now price optional grinding at **0.7 proof bytes per 1,048,576 trials**. The previous selector ranked valid candidates by exact sibling cost and assigned zero price to another window. The new price comes from the [prior timed AVX2 stream](Recovered.md). Around 17 ms per window × 34,000 bytes / 836 seconds gives 0.69 bytes per window to first order in the product score. Hardware and stream duration affect this estimate.

[recovered.py](recovered.py) uses the existing backward induction in [stopping.py](../stopping.py) to generate tables at build time. The runtime keeps the 26-window horizon, accounts for mandatory work, uses logical trial counts and reads no clock. Each level always searches for a valid ticket. Extra windows continue when the estimated benefit exceeds their price. The reader, eligibility thresholds, nonce field widths, proof layout, oracle schedule and fallback are unchanged. This change does not establish a certificate for the recovered schedules.

## Measured AVX2 checks

On one fixed set of synthetic challenge states per schedule, the native test ran the real search with zero preceding probe work. It separately exhausted the optional budget and checked that the first eligible nonce survived. It recomputed the selected digest, threshold, positions and sibling cost. These cases compare the priced selector with mandatory search alone.

| Draws | Mandatory sibling bytes | Selected sibling bytes | Search time |
|---|---:|---:|---:|
| 14/11/9 | 18,332 | 18,148 | 384.3 ms |
| 15/11/9 | 18,975 | 18,293 | 458.2 ms |

All eight terminal tests per schedule passed. Regenerating the zero-price controls reproduced all six previous tables byte for byte. The accelerated readers also accepted the previously signed files with dense differential checks. No fresh signed stream or keyless replay was run for this change.

## Paired projections

[nonce_cost.py](nonce_cost.py) compares five prices on 32,768 simulated streams per schedule. Each pair shares mandatory work, first costs and per-level optional window minima. The table shows the change relative to price zero. The last column adds 0.7 times the window delta to the sibling byte delta. Negative is better. The uncertainty is one paired standard error and excludes model error.

| Draws | Price | Mean optional windows | Mean sibling bytes | Product change in equivalent bytes |
|---|---:|---:|---:|---:|
| 14/11/9 | 0 | 17.145 | 18,129.73 | 0 |
| | 0.7 | 16.509 | 18,130.09 | −0.08 ± 0.10 |
| | 1.5 | 16.159 | 18,130.46 | +0.03 ± 0.12 |
| | 3 | 15.136 | 18,132.39 | +1.25 ± 0.23 |
| | 6 | 13.814 | 18,137.90 | +5.84 ± 0.36 |
| 15/11/9 | 0 | 24.605 | 18,193.35 | 0 |
| | 0.7 | 24.047 | 18,193.51 | −0.24 ± 0.06 |
| | 1.5 | 23.326 | 18,194.34 | +0.09 ± 0.11 |
| | 3 | 22.013 | 18,197.22 | +2.06 ± 0.22 |
| | 6 | 20.190 | 18,205.35 | +8.90 ± 0.37 |

The projected gain is small and inconclusive for 14/11/9. Optional stopping cannot eliminate the long mandatory tail in that schedule.

Follow [the accelerated build instructions](Speed.md). Set `NONCE_PRICE=0` for the previous selector. To rerun the model from the repository root with the generated parameters and NumPy available, use

```sh
OPENBLAS_NUM_THREADS=1 python3 -B submissions/final/rs-guess/positions/nonce_cost.py .lake/recovered-speed/params
```

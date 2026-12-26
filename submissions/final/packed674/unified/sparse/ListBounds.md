# Using the tighter L0 list bound

The four L0 bounds compared below include the [132,000-agreement proof](rs/README.md) and the [width-sensitive 130,000-agreement proof](rs130/README.md). All four apply to 8,388,608 random coordinates and degree at most 32,773. They cover the required tuple widths on a common injective support. They change the agreement threshold or the list cap. The extra 658 positions come from the Merkle collision allowance and do not scale with the list cap. The other 20 positions also remain charged.

## First eligible and adaptive search

Run [list_screen.py](list_screen.py) with the 17/11/9 PMF cache as its argument. It checks the integer draw inequality at the full 1,895 allowance and the separate passing-query pool inequality, then solves the adaptive stopping problem again. The ticket is the integer threshold for a uniform 64-bit lane. Trial counts include all three layers and charge the full final batch. The adaptive column uses 223 chunks with the same fallback penalty as the earlier release candidate.

| L0 agreement | List bits | L0 ticket | First eligible mean trials | First eligible p99 trials | Adaptive mean bytes |
|---:|---:|---:|---:|---:|---:|
| 139,937 | 65 | 77,010,469,981 | 1.207 B | 4.339 B | 39,457.76 |
| 139,937 | 44 | 77,010,469,981 | 1.207 B | 4.339 B | 39,457.76 |
| 135,000 | 57 | 141,392,860,623 | 1.098 B | 4.200 B | 39,396.19 |
| 132,000 | 65 | 206,778,922,038 | 1.056 B | 4.152 B | 39,359.62 |
| 130,000 | 65 | 267,698,353,477 | 1.036 B | 4.130 B | 39,335.47 |

The newer 130,000 profile requires a different width-sensitive pruning proof. It saves a further 24.15 expected bytes relative to 132,000 at 223 chunks. Its 16-opening alternative still takes 21.434 billion p99 trials, so the opening count decision is unchanged.

First-eligible proof size stays at 40,134.21 expected bytes because the position draws are independent of ticket success. With optional search, more eligible tickets give the prover a larger choice of paths for the same work. The preferred bound saves **98.14 expected bytes** at 223 chunks. The model's p99.9 work falls from 8.893 to 8.738 billion trials. At 192 chunks the tighter profile predicts 39,403.23 bytes, saving 54.54 bytes against the previous 223-chunk configuration and cutting the nominal trial budget by 13.9%.

With 16 first-layer openings the 132,000 bound permits a ticket of 3,270,508,506. Removing one 192-byte row and repricing its path gives an estimated 39,435.91 first-eligible bytes before any nonce layout changes. The model requires 40 bits for this draw instead of the available 35 to cover 140 mean waits. Its p99 is 27.015 billion trials. Even at 55 ns per trial and zero fixed cost this projects to 52.0 secure seconds. Keep 17 openings.

The 44-bit and 57-bit list caps may also support cheaper seed probes. The current nonce table occupies 48 bytes and reducing the field widths alone does not remove a whole eight-byte slot. No reduction in verifier time, field values, or sibling widths is assumed here.

These estimates require independent random-oracle answers. The benchmark results and certificate of the original 17/11/9 profile do not transfer to a changed threshold. Use the separate `eleven132` staging profile and recheck Lean, the extractor bounds, replay, and the signed verifier before release.

## Runtime and size tradeoff

Run `python3 -B runtime_frontier.py STREAM CACHE --tight` in this directory with a completed original 17/11/9 stream and its PMF cache. Add `--tight-stream` for a stream that used the new threshold. The audit checks both replay logs, all file hashes, the packing of the three opening nonces and the work charged by the native chooser. The model uses the stopping policy actually stored in the repository. After the nominal budget runs out, it weights the conditional first-hit batch distributions by the probability of reaching each layer without a hit.

The original four-step 223-chunk calibration used 7,482,638,336 trials in both modes. Timed search and opening averaged 79.38 ns per trial with 40.49 s of other work. Secure averaged 55.14 ns with 39.15 s of other work. The table applies ratios 0.021 and 0.035 to those fitted local times. Each row trades additional work for fewer expected bytes. The cap probabilities cover ticket variability under constant throughput only. They omit host noise and any change in the cost of processing additional eligible draws.

| Chunks | Mean bytes | Projected mean timed s | Projected mean secure s | Projected p99.9 secure s | Modeled secure over 20 s |
|---:|---:|---:|---:|---:|---:|
| 0 | 40,134.21 | 2.61 | 3.41 | 13.18 | 0.002% |
| 128 | 39,526.67 | 8.05 | 9.71 | 15.22 | 0.006% |
| 192 | 39,403.23 | 11.60 | 13.82 | 17.16 | 0.018% |
| 223 | 39,359.62 | 13.33 | 15.82 | 18.23 | 0.034% |
| 238 | 39,340.98 | 14.17 | 16.79 | 18.78 | 0.048% |
| 253 | 39,323.66 | 15.01 | 17.76 | 19.34 | 0.067% |
| 268 | 39,307.49 | 15.84 | 18.73 | 19.92 | 0.095% |

At 223 chunks the next 15 chunks buy 18.64 bytes at nearly a further second of projected secure time. The following two increments buy 17.32 and 16.17 bytes and leave progressively less room for machine variability. Select 223 for native testing. Running `python3 -B simulate_search.py 223 --tight` on 100,000 independent simulated draws gave a 39,359.32-byte mean (standard error 0.67), median 39,352, p95 39,691, p99 39,871 and 445 fallbacks. No sample reached 40 KiB. This is a sample, not a maximum proof-size guarantee.

## Revision after the faster width proof

The [width-sensitive proof](rs130/README.md) now checks the binomial numerators directly. It removes the replay concern behind the earlier 132,000 choice. In the same cache, the 130,000 grid took 4.161 CPU seconds to replay versus 20.860 for 132,000. The five supporting modules together took 4.893 seconds versus 3.807 for the previous three. This saves about 15.6 CPU seconds on the isolated comparison. The submission build and full kernel replay must still be measured separately.

The revised candidate uses `UNIFIED_WIRE=eleven130` and 223 chunks. The first-eligible proof on the same signed intermediate and outer development key was byte-identical to the 132,000 fixture, including the 1,125-query trace. Both drew the same first passing ticket on this instance. Adaptive selection benefits from additional eligible tickets even when the first success does not change.

Run `simulate_search.py 223 --width` and `runtime_frontier.py STREAM CACHE --width` to repeat the distribution checks. Use `--width-stream` too when the calibration stream is from this profile. The 100,000 simulated samples had mean 39,337.06 bytes (standard error 0.66), median 39,343, p95 39,684 and p99 39,841. There were 466 fallbacks and no sample at or above 40 KiB. The PMF model gives a 39,335.47-byte mean. Using the original 17/11/9 rate calibration, p99.9 is 8.710 billion trials and projects to 15.37 s timed and 18.18 s secure.

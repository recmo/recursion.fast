# Calibration after #1053

[Official results](Release1053.md) and [local measurements](Release1048.md#pipelined-17119)
are separate draws. [ratios.csv](../ratios.csv) records the quotient of
official time and local time, the denominator source and the recommended
planning factor. These factors are estimates for this host and profile.

| Component | Local | Official | Planning factor |
| --- | ---: | ---: | ---: |
| Lean cold build | 1,048.4 s | 758.7 s | 0.82× |
| Kernel replay | 421.4 s | 583.8 s | 1.39× |
| Gate | 74.5 s | 82.8 s | 1.12× |
| Badge build | 101.7 s | 125.7 s | 1.24× |
| Signed verifier median | 37.518640 ms | 61.964633 ms | 1.66× |
| Timed total | 2,553.302 s | 28.492201 s | 0.0112× |
| Secure total | 2,541.695 s | 85.889900 s | 0.0340× |
| Timed final | 18.631 s | 10.189714 s | 0.55× |
| Secure final | 25.057 s | 18.278140 s | 0.73× |

The four local certification times use [#1043](Release1043.md) as a proxy.
Only the incremental build and development gate were run locally for
#1053. The local stream totals combine the unchanged #1043 steps 1–15
(2,534.671 s timed and 2,516.638 s secure) with #1053's shortened final
request. Intermediate planning factors are the largest paired step ratios
rounded up, 0.0077× timed and 0.0295× secure. The cold build retains the
higher historical recommendation. The verifier threshold is 64/1.66 =
38.554 ms locally. A local median below 38 ms would leave some margin.

## How much search fits?

Use [headroom.py](sparse/headroom.py) to model the secure final step.
A whole-step ratio folds nonce luck into the machine calibration. It
cannot predict an altered schedule or the next draw.

The official stream used 383,595,668 secure queries. The earlier full
17/11/9 run used 7,837,629,520 including 7,482,638,336 known opening
trials. Subtracting its non-search work estimates 28.60 million opening
trials on #1053. Repeating with total query bytes and 40 bytes per trial
gives 28.71 million. Other oracle traffic also varies. Neither estimate
is a direct measurement of the official nonces.

At #1053's 19,039,591 calls/s calibration for 64-byte queries, the
inferred fixed cost is 16.776 s. The actual opening requests are shorter,
and batching, contention and the secure host can affect throughput.
The remaining 3.224 s covers about 61 million total trials. The observed
1.722 s margin represents about 33 million *additional* trials on that
specific draw. The expected first-hit work is 106.62 million trials.
The model gives a median final time of 21.43 s and a mean of 22.38 s.
For a 90% fit at this rate, fixed work would need to fall to 9.36 s.

| Assumed fixed work | Modeled fraction within 20 s | Mean bytes among completions with 0.5 s reserve |
| ---: | ---: | ---: |
| 14.776 s | 56.7% | 40,060 |
| 15.776 s | 44.6% | 40,079 |
| 16.776 s | 30.4% | 40,098 |
| 17.776 s | 15.9% | 40,116 |

The alternative modeled here uses the first eligible L0 and L1 openings,
then searches L2 up to a deterministic total trial budget, accounting for
earlier batches. If the window is empty it continues to the first hit.
It chooses the shortest eligible L2 path. The reserve applies only to
optional work. This preserves the modeled completion set at constant
throughput, but scoring paths and timing variation can cost real time.
It adds no openings. The verifier still checks one selected candidate.
The model estimates 36.5 bytes saved with the reserve and 57.0 without,
relative to the 40,134.21-byte mean. These are hypothetical improvements,
not differences against the 40,337-byte official sample. No new prover
or verifier was submitted.

Removing one opening at the same domain sizes and agreement bounds
would save 698–789 mean bytes. Even the cheapest removal, L0, needs
about 232 seconds of expected search alone at the current ticket price.
Prefer reducing fixed work or encoding overhead before adding search.

Run from the sparse directory in the Nix shell. Use a new PMF cache path
or a matching 17/11/9 cache. The script checks normalization and exact
first moments before using the histograms.

```bash
python3 -B headroom.py "$cache"
python3 -B -m unittest test_headroom test_nine_pmf test_merkle_pmf
```

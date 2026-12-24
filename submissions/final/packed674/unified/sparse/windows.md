# Sparse 17/12/10 nonce windows

The original fixture’s 900/400/96 million trial windows give an estimated **88.27%**
chance of a terminal proof below 40 KiB. Keeping those first two windows
and increasing the last to 384 million raises the estimate to **95.70%**.
The candidate in commit `64f811b` uses a 1,200 million final-layer ceiling
with deterministic batch stopping.
It reaches an estimated **98.47%** with 1.788 billion mean draw trials,
against 1.823 billion for the original full windows. The higher ceiling can
increase tail latency, and early stopping can produce larger successful proofs.
One local 16-step timed stream produced a 40,711-byte final proof with
1,125 queries and 20,695 sibling bytes. The final request took 789.272 s.
This sample establishes neither a success rate nor secure replay time.

## Fixture check

Run from the repository root in the Nix development shell.

```sh
sp=submissions/final/packed674/unified/sparse
python3 -B "$sp/windows.py" --fixture .lake/674work/unified/sparse-live
python3 -B "$sp/nonce_risk.py"
```

Omit `--fixture` for the forecast alone. The fixture check parsed 1,118
entries in `terminal.trace`, recovered all 39 leaf positions from the
Merkle headers and independently calculated the sibling lengths with both
path traversals in [schedule.py](../terminal/schedule.py). The resulting
9,147 + 6,567 + 4,762 = 20,476 path bytes give a 41,700-byte logical
proof and a **40,492-byte physical proof**, 468 bytes below the threshold.
Restoring the 21 nonces, zero suffixes and displaced path bytes from
`inplace.bin` reproduced `terminal.bin` byte for byte. This unsigned
offline fixture validates the wire arithmetic. One sample cannot validate
a probability forecast.

The logical fixed contribution is 21,224 bytes including the front. Each
of 17 zero suffixes frees 64 bytes. Replacing 21 eight-byte fields with
384 packed bits frees another 120 bytes, for total savings of 1,208.
The physical contribution is therefore 20,016 bytes and a hit requires
**at most 20,943 sibling bytes**. The script tests 40,959, 40,960 and
40,961 bytes, as well as partial final batches.

## Estimates

Windows and work are in millions of draw trials across the three layers.
The size columns are bytes. Extension is the chance that at least one
window has no eligible ticket. A zero window goes directly to the first
eligible ticket. All columns except the last assume the full windows.
The last column uses the candidate’s final-layer cutoff.

| Windows | Hit % | SE, pp | Size p50 | Size p95 | Size p99 | Extension % | Mean work | Work p95 | Work p99 | Cutoff mean |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0/0/0 | 21.225 | 0.025 | 41174 | 41516 | 41639 | 100.000 | 1228.3 | 3085.4 | 4513.6 | 1228.3 |
| 0/0/96 | 82.323 | 0.136 | 40772 | 41111 | 41207 | 100.000 | 1323.3 | 3180.4 | 4608.5 | 1256.1 |
| 0/0/500 | 94.207 | 0.217 | 40649 | 40987 | 41106 | 100.000 | 1727.3 | 3584.4 | 5012.5 | 1294.5 |
| **900/400/96** | **88.274** | 0.092 | 40710 | 41052 | 41176 | 55.929 | 1822.5 | 3316.2 | 4735.7 | 1747.9 |
| 400/900/96 | 91.587 | 0.067 | 40678 | 41020 | 41144 | 66.270 | 1984.9 | 3690.5 | 5117.4 | 1906.1 |
| 600/500/296 | 94.637 | 0.128 | 40645 | 40986 | 41109 | 62.148 | 1925.1 | 3572.3 | 4997.9 | 1666.2 |
| 400/500/496 | 96.270 | 0.143 | 40615 | 40955 | 41076 | 72.048 | 2039.1 | 3770.8 | 5197.9 | 1591.1 |
| 900/400/384 | 95.695 | 0.132 | 40616 | 40957 | 41081 | 55.929 | 2110.5 | 3604.2 | 5023.7 | 1767.3 |
| 900/400/1200 | 98.474 | 0.105 | 40551 | 40891 | 40990 | 55.929 | 2926.5 | 4420.2 | 5839.7 | 1787.5 |
| 1200/600/384 | 97.047 | 0.092 | 40583 | 40926 | 41050 | 38.563 | 2471.5 | 3748.2 | 5158.5 | 2118.5 |
| 1800/800/192 | 96.997 | 0.047 | 40556 | 40926 | 41052 | 21.416 | 2940.9 | 3776.4 | 5132.9 | 2764.8 |
| 900/900/900 | 99.002 | 0.061 | 40494 | 40835 | 40959 | 40.769 | 3045.5 | 4497.3 | 5921.5 | 2179.4 |
| 3600/1600/384 | 99.854 | 0.005 | 40368 | 40708 | 40835 | 2.618 | 5602.4 | 5584.0 | 6207.4 | 5223.0 |

Layer 2 is the cheapest place to find extra eligible tickets. The three
thresholds divided by 2^64 imply mean first-hit waits of 886.56, 340.46
and 0.865 million trials. The original windows therefore expect about
1.02, 1.17 and 111.02 eligible candidates before fallback. Shifting work
to layer 2 can help even when nominal window totals match. The gain
depends on how much the remaining path must shrink.

## Selection and fallback

For one layer let p be its per-trial ticket probability, W its window
and F(x) the conditional probability of a path of at most x bytes for an
eligible ticket. The search chooses the smallest path and then the smallest
nonce in ascending order. If no ticket qualifies, it continues with the
first eligible nonce after W. The resulting CDF is

```text
1 - (1 - p F(x))^W + (1 - p)^W F(x).
```

The model convolves these three laws. It counts every submitted trial in
the fallback batch. In each layer the extra work is zero with probability
1 − (1 − p)^W. Otherwise it is a geometric number of 262,144-trial batches
with success probability 1 − (1 − p)^262144. The work quantiles use the
product of the three probability generating functions. The largest
window setting has a p95 equal to its nominal total because fewer than
5% of runs extend a window.

The candidate’s cutoff applies only to layer 2, after the first two path
lengths are fixed. Process batches in nonce order, using the same final
partial batch and tie-break as the full search. Stop after the first
batch whose best path fits the remaining allowance. If none fits, use
the current minimum or the same first-eligible fallback when empty.
This preserves the under-target event for each fixed oracle stream.
It may select a larger proof when the full search would have found a
shorter one. Conditional on the remaining allowance x, each batch is sent
with probability (1 − p F(x)) raised to the number of earlier trials.
The script sums these costs over the two-layer prefix distribution and
checks the hit probability against the independent convolution. Full
window work quantiles bound the cutoff work quantiles from above.

The in-place format in [holes.rs](holes.rs) has **no fallback encoding**.
The search extension above is different from the earlier optional
full-width nonce layout. Overflow fails encoding. All listed windows fit
the 38/36/32-bit draw slots. With independent uniform tickets, the
[nonce risk calculation](nonce_risk.py) bounds overflow across all 21
fields by approximately 2^−210.30. These forecasts neglect that rare
event. No overflow or rejection code is changed.

## Uncertainty

The default run uses eight independently seeded batches of 25,000 paths
per layer, with 40-bit multiply-and-shift draws on the existing domains.
It retains repeated positions and the ragged last tree. The reported
Monte Carlo standard error in percentage points is the sample standard
deviation of eight separate hit estimates divided by √8. It measures
simulation variability only. It excludes bias from rare unobserved short
paths, dependence between oracle outputs, and native implementation or
runtime differences. Tail quantiles can move in discrete steps. For a
sensitivity check increase `--count` or `--batches`.

Work counts cover draw trials only. They exclude additional position
hashes, commitments, opening reconstruction, the intermediate proof and
service latency. The 238.77-second four-worker fixture in
[Transport.md](Transport.md) used the offline test oracle with no search
extensions. Its elapsed time cannot establish either timed or secure
runner headroom. The cutoff needs a native trial and deterministic
secure replay before choosing it for a release.

## First eligible nonce

The first eligible nonce preserves the raw sibling distribution under
independent uniform oracle draws. It retains all three ticket thresholds.
The exact distributions give these means for the current domains.

| Layer | Openings | Expected sibling bytes |
| --- | ---: | ---: |
| 0 | 17 | 9,367.435868 |
| 1 | 12 | 6,505.969461 |
| 2 | 10 | 5,268.292152 |

Adding the 20,016 fixed and opened-row bytes gives **41,157.697481
expected proof bytes**. The first-eligible selector has median 41,174,
p95 41,516 and p99 41,639 bytes. Mean draw work is 1.228 billion trials,
including the rest of each last batch. The p95 and p99 trial counts are
3.085 and 4.514 billion. These are distribution estimates, not timings.

Run `python3 -B "$sp/first_eligible.py"` for the exact first moment
without computing the full distributions. The calculation groups equal
subtree spans by their two possible preimage counts at each depth. Its
integer total agrees with the full PMF at production sizes and on 1,008
small cases, including zero draws and leaves with zero mass.

## Distribution with deterministic batch stopping

[The exact integer recurrence](merkle_pmf.py) counts ordered 40-bit draws,
including duplicate positions and the shorter leaves in the uneven tree.
It uses the revealed-node decomposition described in
[Merkle Multi-Proofs](https://xn--2-umb.com/25/merkle-multi-proof/).
A visited parent with only one visited child incurs one sibling digest.
With both children visited, convolve the two costs and count all ways of
assigning the ordered draws to the children. The three histograms have
7,835, 3,356 and 2,556 distinct costs.

[The stopping model](stopping.py) converts these counts to binary64
probabilities and assumes independent uniform oracle answers. For a fixed
prefix, let F(x) be the last path CDF, p the ticket probability, K the
largest path that fits and B the batch size. A complete batch has chance
`1 − (1 − p F(x))^B` of producing a path at most x. For x below K,
weight each batch by the probability all earlier batches missed K.
Count the final short batch at its actual length. If the entire window
contains no ticket, the first eligible draw has CDF F. At or above K the
CDF equals that of a full-window search.

For 900/400/1,200 million draws, the model gives a 98.432% probability
of landing below 40 KiB. Changing only the strict stopping threshold gives
the following estimates. Work includes fallback batches and excludes
other oracle queries.

| Stop below (bytes) | Mean bytes | Median | p95 | p99 | Mean draw trials |
| --- | ---: | ---: | ---: | ---: | ---: |
| 40,960 (current) | 40,861.73 | 40,895 | 40,959 | 40,990 | 1.788 billion |
| 40,800 | 40,726.09 | 40,740 | 40,892 | 40,990 | 1.980 billion |
| 40,700 | 40,662.14 | 40,649 | 40,892 | 40,990 | 2.153 billion |
| Full windows | 40,527.40 | 40,551 | 40,892 | 40,990 | 2.926 billion |

Full windows lower p95 by 67 bytes at a cost of 64% more mean trials.
The 40,800 cutoff reaches the same modeled p95 for 11% more mean trials.
Neither alternative has been timed in a full stream.

```bash
RF_FULL_PMF=1 python3 -B "$sp/test_merkle_pmf.py"
python3 -B "$sp/stopping.py" --cutoffs 40960 40800 40700 0
```

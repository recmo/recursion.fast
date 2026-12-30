# Removing one fold at fixed rate and query count

The 4/3/4 schedule halves the first polynomial length and first domain.
The second row contains eight field elements instead of sixteen, so the
second polynomial length and all later domains stay unchanged. A 3/4/4
schedule halves the number of first-row lanes and keeps the first domain
unchanged. Both remove one binary fold.

## Native opening measurements

These are local medians of three synthetic dense openings per profile
on f4fda1ac51f9. [Raw measurements](fixed.csv) include byte counts,
oracle calls, trace lengths and hashes. All 18 passed compact round trips,
dense replay and eight negative tests each. The two 4/3/4 rows per family
use separate transcript domains. Differences between those rows include
sampling noise.

| Family | Folds | First ticket | Compact bytes | L0 siblings | Prover s | Replay ms | Calls |
|---|---|---|---:|---:|---:|---:|---:|
| Short | 4/4/4 | original | 32,529 | 8,267 | 8.53 | 6.26 | 911 |
| Short | 4/3/4 | original | 30,332 | 7,963 | 5.79 | 4.41 | 885 |
| Short | 4/3/4 | revised | 30,041 | 8,057 | 6.07 | 5.07 | 875 |
| Full | 4/4/4 | original | 35,124 | 9,426 | 7.70 | 8.60 | 941 |
| Full | 4/3/4 | original | 32,886 | 8,806 | 6.23 | 5.83 | 910 |
| Full | 4/3/4 | revised | 32,979 | 8,930 | 6.05 | 5.61 | 913 |

* Short uses master's 15/12/9 draws, 14 active lanes, 26-window selector
  and 84 live pages in both runs. L0 goes from 24,832/15,204,352 to
  12,416/7,602,176. L1 and L2 stay at 1,552/3,801,088 and 97/2,752,512.
  Even 16 lanes only fit 97 pages after the cut. This rules out the
  127-page witness at these dimensions.
* Full uses the earlier full-length 17/11/9 profile, first eligible
  selection, 16 transmitted lanes and 128 live pages in both runs.
  L0 goes from 32,768/8,388,608 to 16,384/4,194,304. L1 and L2 stay at
  2,048/8,388,608 and 128/3,145,728. The reduced layout fits 128 pages.

The fixed saving is 248 bytes for the fold and high term plus 128 bytes
per middle query, less six bytes of lost nonce savings. That gives 1,778
short and 1,650 full. Independent paths lose one level at L0. Shared
paths, ragged leaves and nonce selection affect the actual sibling bytes.

The full control deliberately sends all 16 lanes to isolate the fold.
The [earlier nine-column control](timings.csv) used 144 live pages and
had median 33,373 bytes. Against that control the revised full opening
saves only 394 bytes by difference of medians. Its fixed part grows from
12,496 to 12,750 bytes. The earlier [3/4/4 opening](Paired.md) had a
32,427-byte median. These separate measurements give no evidence that
4/3/4 recovers the 1,073 bytes of extra sponge and reveal overhead.

## Soundness scope

[Fixed.lean](Fixed.lean) checks dimensions and the first draw inequality
assuming agreement halves while exceptional allowances remain fixed.
The old tickets fail under those assumptions. The revised maxima are
4,889,275,328,480 for 56,020 sites and 245,154,172,248 for 65,678 sites.
The revised short run recomputes L0 label widths with the 1600 split
and reuses the control stopping tables. Full retains its byte widths.

These numerical checks leave agreement, probe prices, label bounds,
completeness, the composed 128-bit theorem, extractor fuel and qV open.
The native runs use padded CRT workspaces and synthetic statements.
They omit the recursive verifier and signed service. Production dispatch
and its general fallback are unchanged. No submission score was measured.

## Reproduction

Set MASTER_NATIVE to the absolute staged master directory as in
[Bench.md](Bench.md). In the Nix development shell run

```sh
p=submissions/final/rs-guess/positions
bash "$p/fixed.sh" "$PWD/.lake/fixed-openings"
lean -j1 "$p/Fixed.lean"
```

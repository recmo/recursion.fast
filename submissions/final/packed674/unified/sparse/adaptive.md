# Adaptive search for 17/12/9

The optional native overlay expects the first-eligible source after the
17/12/9 transformation. Run `python3 -B adaptive_stage.py DIR CHUNKS`
in the Nix development shell. Each chunk costs 128 full batches of
262,144 requests (33,554,432 draws). CHUNKS must be between 0 and 511
inclusive, leaving room even in the middle layer's 34-bit nonce field.
Zero chunks always uses the first eligible nonce. All thresholds and
wire fields are unchanged. Only the search stopping rule changes.

L0 and L1 keep the shortest eligible sibling path, then the earliest
nonce on ties. At each chunk boundary they stop if the best size is at
most the stored limit for the remaining chunk count. The next layer
inherits all unspent chunks. L2 spends all remaining chunks. If the
budget reaches zero, each layer still lacking a ticket takes the first
eligible nonce, with no more optional work. This fallback can exceed the
nominal draw budget. The implementation checks every batch against
the corresponding packed nonce limit and fails before overflow. It
preserves the batch order, eligibility test and transcript code.

## Model

Under independent uniform draws, for a chunk of size d, ticket probability
p and raw sibling CDF F, its minimum Y has CDF 1 − (1 − pF)^d. Y is infinite
if the chunk finds no eligible ticket. Given j remaining chunks and current
best length x, stopping costs x plus the expected cost of the later layers
with j chunks. Continuing costs the expected value at j−1 with incumbent
min(x,Y). Each value function is nondecreasing and 1-Lipschitz in x by
induction. Consequently the stop decision is a single size threshold.
The recurrence charges 1,000 equivalent bytes per billion draws over
budget to reduce tail risk. This is a modeling choice. At 238 chunks
it adds about 3.58 expected bytes and lowers the modeled overrun
probability from 8.65% to 0.68% compared with a zero penalty.

A separate forward calculation propagates the probability that a layer
finishes at each remaining budget. If no eligible candidate exists at
exhaustion, the first missing layer and all later layers pay independent
first-hit fallback costs. Work quantiles include every fallback batch.
The reported mean subtracts the accounting penalty. The table contains
only integers and is independent of the actual input and oracle key.

| Chunks | Nominal and p99 draws (B) | p99.9 draws (B) | Overrun | Optimal static mean bytes, same grid | Adaptive mean bytes |
|---:|---:|---:|---:|---:|---:|
| 223 | 7.483 | 8.502 | 0.809% | 39,713.56 | 39,664.14 |
| 238 | 7.986 | 8.919 | 0.677% | 39,694.74 | 39,645.72 |
| 253 | 8.489 | 9.339 | 0.570% | 39,677.19 | 39,628.56 |
| 268 | 8.993 | 9.762 | 0.484% | 39,660.77 | 39,612.52 |

These are model results. Use the measured fixed and per-trial costs of
the active binary to choose the chunk cap.

## Reproduce

Run these commands from the sparse source directory. Use an empty cache
path to recompute the raw integer histograms. Set NINE_TERMINAL to a copy
of a first-eligible 17/12/9 terminal source directory. Tests read that
directory without changing it.

```bash
export NINE_PMF=/tmp/nine-pmf.json
nice -n 19 python3 -B nine_adaptive.py "$NINE_PMF" --emit /tmp/limits.json
cmp /tmp/limits.json adaptive_limits.json
nice -n 19 python3 -B nine_adaptive.py "$NINE_PMF"
nice -n 19 python3 -B test_nine_adaptive.py -v
```

The tests compare against exhaustive small decisions, regenerate both
512-entry tables and compile the actual staged Rust chooser with a mock
oracle. The mock reduces batch size while preserving 128 batches per
chunk. It checks threshold equality, ties, budget transfer, packed limits,
and the first-hit fallback after an empty search window.

## Alternative 17/11/9 profile

Apply `eleven_wire.py` and `eleven_domain.py` to a fresh first-eligible
17/12/9 directory, then run `python3 -B adaptive_stage.py DIR CHUNKS --eleven`.
The stage checks the changed domains, ticket prices and packed nonce
positions before installing the 35/37/34-bit limits. Existing 17/12/9
commands and tables are unchanged. Use a separate PMF cache when
regenerating this profile.

```bash
export ELEVEN_PMF=/tmp/eleven-pmf.json
nice -n 19 python3 -B nine_adaptive.py "$ELEVEN_PMF" --eleven --emit /tmp/limits11.json
cmp /tmp/limits11.json adaptive_limits_11.json
nice -n 19 python3 -B nine_adaptive.py "$ELEVEN_PMF" --eleven
```

Set ELEVEN_TERMINAL to the alternative first-eligible terminal source
directory before running the same test suite. Its staged mock also
checks rejection with the wrong profile flag.

| Chunks | Nominal and p99 draws (B) | p99.9 draws (B) | Overrun | Optimal static mean bytes, same grid | Adaptive mean bytes |
|---:|---:|---:|---:|---:|---:|
| 223 | 7.483 | 8.893 | 0.542% | 39,506.61 | 39,457.76 |
| 238 | 7.986 | 9.184 | 0.423% | 39,488.10 | 39,438.38 |
| 253 | 8.489 | 9.482 | 0.333% | 39,470.63 | 39,420.38 |
| 268 | 8.993 | 9.787 | 0.265% | 39,454.12 | 39,403.60 |

With zero optional chunks the first-eligible mean is 40,134.21 bytes
and p99 work is 4.339 billion draws. The larger domain changes the
non-search cost independently of these trial counts.

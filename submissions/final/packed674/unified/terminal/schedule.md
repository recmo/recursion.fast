# Opening schedules for the unified 21-bit stack

Packing four subfield limbs per extension coefficient gives 2^19
coefficients and three four-fold levels. Their degrees remain 32,773,
2,051 and 131 with 128 low coefficients at the end. The word-aligned
front occupies 6,208 bytes, 16 fewer than the joint release. Beyond it
there are 5,192 fixed bytes, row payloads of 256, 256 and 240 bytes per
draw, and three Merkle multiproofs. Repeated draws still transmit full rows.

**Changing the opening counts alone is unlikely to reach 40 KiB.**
The simplest protocol change to try first is 17/12/10. It keeps all three
domains and agreements, all 90 numerical bands, the number of digest
expansion queries at each level, and the short label depths. The first
and middle query thresholds change to 20,807,050,464 and 54,181,661,054.
The last remains 21,333,302,637,708. Switching prices become 26 and 21.
The candidate still needs a matching wire layout, query counts, verifier,
extractor, full security proof, service replay and timing.

The 17/12/9 alternative expands the last domain from 2,359,296 to
4,194,304, raises its agreement from 1,089 to 1,331 and changes its query
threshold to 316,062,102,884. It saves another 123 bytes at the simulated
median while increasing encoding and commitment work. The native domain
log still needs at most 2^20 groups at this level.

## Forecast

Each window is in millions of nonce trials. An empty window continues to
the first admissible nonce. The expected work column includes that tail.
These are model outputs. The larger windows have no measured service
throughput, secure replay or step-limit result.

| Domains | Draws | Windows | Fixed bytes | p05 | Median | p95 | Mean attempts |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Release | 18/13/10 | 16/5/6 | 21,736 | 43,096 | 43,529 | 43,876 | 32.1 M |
| Release | 18/13/10 | 256/80/96 | 21,736 | 42,389 | 42,728 | 43,005 | 432.0 M |
| Release | 17/12/10 | 900/400/96 | 21,224 | 41,512 | 41,918 | 42,260 | 1,822.4 M |
| Expanded last | 18/13/9 | 256/80/96 | 21,496 | 42,233 | 42,605 | 42,884 | 443.3 M |
| Expanded last | 18/12/9 | 256/400/96 | 21,240 | 41,825 | 42,228 | 42,569 | 868.4 M |
| Expanded last | 17/12/9 | 900/400/96 | 20,984 | 41,330 | 41,795 | 42,136 | 1,833.7 M |
| Expanded last | 17/12/9 | 3600/1600/384 | 20,984 | 41,020 | 41,423 | 41,764 | 5,602.5 M |

The model samples 100,000 independent paths per distinct layer and
schedule from 40-bit digits, counting variable-width siblings in the
ragged tree. It checks the sorted prefix calculation against a separate
heap traversal. For a one-path empirical CDF F, ticket probability p and
window W, the best-path CDF is
`1 - (1 - p F)^W + (1 - p)^W F`. This includes the first-hit fallback
and assumes independent random-oracle samples. Three independent cost
distributions are convolved. Tiny tail probabilities are sensitive to
finite sampling. Even the largest screened window puts the fifth
percentile above 40,959 bytes.

## Checks

Run from the repository root in the Nix development shell with a built
joint run's `work/tree` as `$tree` and a separate output directory as
`$out`.

```bash
t=submissions/final/packed674/unified/terminal
python3 -B "$t/schedule.py" "$tree/submission/PackedBands.lean"
bash "$t/schedule-check.sh" "$tree" "$out"
python3 -B "$t/schedule_trace.py" "$signed_joint_file"
python3 -B "$t/schedule_trace.py" "$unified/terminal.bin" "$unified/terminal.trace"
```

Lean checked the row arithmetic, list-size and load inequalities, seed
and fold prices and fixed byte counts. The generated last-layer proof
checks coverage and all 29 repriced bands with the existing kernel-checked
`RawBand.check` and `RawBand.valid`. These checks establish numerical
conditions separately from the end-to-end certificate.

The trace reader checks the ticket lane and serialized nonce of each
draw, follows the chained answers and reconstructs the exact multiproof
size by two methods. On the certified joint fixture it recovers 21,752
fixed bytes plus 9,975, 6,967 and 4,947 sibling bytes, totaling 43,641.
It is a byte-count check and does not verify signatures.

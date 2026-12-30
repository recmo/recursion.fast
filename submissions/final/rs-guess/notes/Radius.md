# Larger decoding radii for the 15/12/9 schedule

This is a standalone certificate for the same three random domains, degrees
and list sizes as the current submission. It leaves the packaged verifier,
prover and their prices unchanged.

| Layer | Sites | Degree | List cap | Old marks | New marks | Additional correctable errors |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,837 | 2⁷⁷ | 112,000 | 108,700 | 3,300 |
| L1 | 3,801,088 | 1,555 | 2⁷⁷ | 8,100 | 7,870 | 230 |
| L2 | 2,752,512 | 100 | 2⁷⁶ | 750 | 710 | 40 |

The list theorem requires 15 more matching positions than the marks column
to cover repeated points. The resulting Hamming radii are 15,095,637,
3,793,203 and 2,751,787. The draw calculation uses the existing 20-position
allowance instead. With the same number of draws, the largest integer tickets
satisfying the draw inequality become 7,677,137,882,534, 7,840,049,184,629
and 7,727,021,633,400. These values still need separate accounting for the
wire format and replay before use in a submission.

## Proof

The two widest L0 and L1 regions use variable-length intervals. Starting at the
previous endpoint, the fitter increases the interval length until the rounded
dual fails, then bisects twice. Each accepted interval passes the integer
checker on the entire grid. The other regions retain the dyadic search.

The L2 widest region needs 83 bands. The existing per-region bound rounds
64 bands at 2⁻²⁶⁴ each up to 2⁻²⁵⁸. CountedCover instead carries the actual
count through the union bound. It checks the interval chain, proves that
every mixture is valid, and pays for all bands, including the 19 beyond 64.
The three counts are 69, 65 and 85. Adding 13 for duplicate points gives
232 / 2²⁶⁴, below 2⁻²⁵⁶. The original schedule used 124 / 2²⁶⁴.

## Reproduction

From this directory in the project development shell, with NumPy and SciPy
available, run the following. The generator needs the same reference git
object as layer_search.py. Set LEAN_PATH to the built submission modules
and their dependencies. Use a fresh output directory so the generated
ShortLayer modules take precedence over the release versions.

```bash
out=$(mktemp -d)
python radius.py "$out"
(
  cd "$out" || exit 1
  export LEAN_PATH="$out:$LEAN_PATH"
  for module in CountedCover ShortLayer0 ShortLayer1 ShortLayer2Part{0..6} ShortLayer2 Radius
  do
    lean -j1 -s131072 -o "$module.olean" "$module.lean" || exit 1
  done
)
python radius_holdout.py
```

Pass `--refit` to repeat the search. Generation from the checked-in
weights still recomputes the grid cells and Lean checks all inequalities.

## Selector model

At a 1,600/295 split and 26 windows, each policy uses 100,000 training
samples with seed 401. The two independent holdouts use 50,000 samples
each with seeds 769071 and 2950122. The means across both are as follows.

| Metric | Baseline | Larger radius |
|---|---:|---:|
| Selected bytes | 35,988.48 | 35,889.76 |
| Mandatory trials | 11.42 M | 7.62 M |
| Total trials | 28.11 M | 25.77 M |

The selected proof still exceeds 32 KiB. Trial counts exclude tree hashing,
signature generation and verification. They do not measure wall time.

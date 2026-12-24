# Extending the middle domain for 17/11/9

The earlier screen held the domain-log group counts fixed. Candidate 30 reserved 2^24 **words** for each layer, used five words per group of four evaluations and limited the middle layer to 2^20 groups. Raising this limit to 2^21 uses 10,485,760 reserved words at most. The memory layout, group stride and per-query probability bound are unchanged. The new middle domain fits the existing 2^23 limit in the repeated-coordinate and collision proofs.

| Layer | Domain | Height | Degree | Agreement | Retained | Draws | Threshold | Nonce bits |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| First | 8,388,608 | 23 | 32,773 | 139,937 | 2^17 | 17 | 77,010,469,981 | 35 |
| Middle | 8,388,608 | 23 | 2,051 | 16,903 | 2^21 | 11 | 21,571,740,559 | 37 |
| Last | 3,145,728 | 22 | 131 | 1,238 | 2^24 | 9 | 165,199,107,254 | 34 |

The middle layer keeps 2,048 coefficients per CRT block. The domain covers exactly 512 full eight-block tiles. Both portions of the last ragged heap divide evenly into 1,024-position tiles. No extra row or partial tile is required. The extra work is 4,194,304 middle positions and 786,432 last positions. Scaling candidate 30's measured encoding and tree costs by those fractions predicts about 3.5 additional local seconds for the timed prover. Secure overhead needs a separate measurement.

The [numerical pass](eleven_domain.py) recomputes every trial fee and cost in the two changed layers using integer ceilings, then checks the exact mixture budget. It keeps candidate 30's 74 bands, trial parameters, interval endpoints, 65/66/70 list bits, 7/4/3 powers and 50/83/114 per-thousand allowances. Both new retained counts satisfy the marked-family bound. The middle layer uses one fewer transmitted row, saving 256 bytes on the fixed prefix. The height increases by one, so the worst-case opening count still decreases from 12 × 23 to 11 × 24 queries before adding the shared overhead. The 9 + draws switch price updates automatically.

`ingest_static` charges 19,541,757,304,132 steps in addition to the setup and finish allowance of 250,000,000,000,000 + 309t. The total leaves 3,439,635,464,644 fixed steps below `indexed_resources`. The stage does not change the declared budget. The numerical and domain edits touch seven Lean files and native `mod.rs`. Apply [the wire pass](eleven_wire.py) first to a copy of the 17/12/9 stage, followed by the domain pass.

```sh
sp=submissions/final/packed674/unified/sparse
python3 -B "$sp/eleven_wire.py" lean "$copy/lean"
python3 -B "$sp/eleven_domain.py" lean "$copy/lean"
python3 -B "$sp/eleven_wire.py" native "$terminal"
python3 -B "$sp/eleven_domain.py" native "$terminal"
python3 -B "$sp/nine_adaptive.py" "$work/eleven-pmf.json" --eleven --millions 8000 --prices 1000
```

## Expected sizes and work

First eligible averages 40,134.21 bytes with 1.207 billion mean batched trials and 4.339 billion p99. For the shared budget of 238 chunks of 128 batches each, the adaptive policy predicts 39,438.38 bytes, versus 39,645.72 for candidate 30's 17/12/9 schedule with the same policy parameters. This is a 207.34-byte incremental saving. The 17/11/9 trial distribution has mean 7.989 billion, p99 7.986 billion and p99.9 9.184 billion because fallback batches are rare.

Increasing the last domain reduces fallback probability but lengthens the authenticated paths. In a separate screen using the largest admissible retained lists with the compact bands, the 17/11/9 means were approximately 39,438, 39,455 and 39,576 bytes for last domains 3,145,728, 4,194,304 and 8,388,608. The largest option also requires extending the last domain log. The selected power-of-two retained counts change the first of those means by less than one byte.

The focused Lean checks passed on the candidate 30 dependency overlay for both revised mixture modules, their coverage, the domain log, the tree and graded-height modules, and the complete marked-family and draw-price sections. The two staging passes composed on copied Lean and Rust files. These checks and the forecasts do not establish full certification or timed and secure replay.

## Integrated checks

The larger domain needs a matching bound in both native access paths.
The library sampler used the packed layer heights even when the terminal
tree used its own larger middle domain. The staging pass now compiles
the original domain module against the terminal's local layer table.
The boundary test compares aligned batches and individual point queries
at the beginning and end of each level, then checks out-of-range rejection.

The row-reader proof charges one branch plus 8,661 + 7,675 × height per
position, totaling 3,665,326,768,128. The kernel recomputes 457,363
terminal statements plus 560,735 for the rest of the machine. The
cached build through Solution passed. These checks cover development
sources and do not certify an archive.

For rapid iteration, use a fresh output directory with a shared Cargo
cache, the terminal sources from the chosen staging pass, a signed J,
and a separate local oracle key for BEEP. Use a 64-digit hex string for
the last argument. The fixture's original verification key comes from J.

```bash
export CARGO_TARGET_DIR="$work/fixture-target"
export TERMINAL_SRC="$work/eleven4-native/asm-accelerated/src/terminal"
outer=$(printf %s fixture-adaptive | sha256sum | cut -c1-64)
bash "$sp/run.sh" "$work/trial" "$work/term-matrix.packed" "$work/signed5/proof-5.bin" "$outer"
```

The generated `inplace.bin` and `terminal.trace` are unsigned outer
development artifacts. Replay them with the current development gate
object using `check-replay.sh`. Only the full package run obtains the
final signed file for release measurements.

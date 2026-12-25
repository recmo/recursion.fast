# Terminal arithmetic and matrix checks

For the default prover build and fixture, see [Terminal prover](open.md).

Run these commands from the repository root in the Nix development shell.
Set `run` to an existing certified joint run containing `work/tree`. The
native test needs a staged packed Rust source tree and the checkpoint stream
described in the [unified notes](../README.md).

```bash
nix develop --command bash --noprofile --norc
u=$(realpath submissions/final/packed674/unified)
run=$(realpath .lake/674work/unary/joint/cert/logs/cert/run.8Srzjx1b)
stream=$(realpath .lake/674work/unified/stream15)
out=$(realpath -m .lake/674work/unified/terminal-check)
bash "$u/test-checkpoint.sh" "$stream"
bash "$u/check-lean.sh" "$run" "$out" "$stream"
(
    cd "$run/work/tree"
    export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
    ps -eo pid,etime,rss,comm --sort=-rss | head
    lean -j1 -s131072 --run "$u/TerminalBench.lean"
)
```

The check script runs `MeasureCircuit` for the original cost experiment
and `TerminalMeasure` for the specialized program. The latter fixes the
two-child mode, reads the unified header and accumulator, checks A and B
against Keccak outputs and wires one signature walk. The native witness
has 2,052 trace rows, 399 chain rows, 32 key rows, 16 path rows, two
statement rows and 59 padding rows. The public front check binds F.
`Terminal.bind_final` proves this using the three header links and the
accepted front. The typed circuit establishes the links from the signed
packet and the two statement hashes.

| Measurement | Specialized program |
| --- | ---: |
| Expanded program rows | 310,609 |
| Written base-field cells | 293,408 |
| Auxiliary rows | 219,043 |
| Auxiliary bit words | 209,632 |
| Matrix entries | 2,104,722 |
| Distinct active committed addresses | 510,422 |
| Live non-bit 16,384-word pages | 22 |
| Packed bit planes | 13 |
| Padded Keccak rows | 2,560 |
| Six-state physical layout, K words | 796,816 |
| Remaining K words in the 21-bit stack | 251,760 |

The physical count reserves 384,000 state words, 360,448 moved words,
34,875 trace words, 597 signature words, 8,704 rate input words and 8,192
K-word equivalents for the packed bits. It excludes unused gaps. Keeping
this page layout and reducing the state count to three would still use
604,816 words, exceeding a 20-bit stack by 80,528.

`TerminalBench` builds an evaluation table from the program at runtime.
The static checker recomputes the matrix and validates the evaluation plan.
`Matrix.Cache.correct` proves that successful checking and a valid layout
give the required matrix evaluation. The trial produced 2,230 high groups,
52,231 middle groups, 24,667 low patterns, 323,850 unit terms and 282,119
weighted terms. For coordinates `(i+5,i*i+1)` with `0 ≤ i < 43`, the result
was `(1311561097407773011,10356891465783386094)`. Two interpreted runs
spent 1,978 and 2,627 ms on the individual evaluation after building and
validating the cache. Neither measures compiled badge startup or verification.

## From the opening to the two signed children

`grid_stage.py` installs the unary front specification in the packed
knowledge argument. It uses `Grid.frontSpec` in the sampled test and the
late extraction proof. After opening the committed stack, `Paid.eligible`
yields `Grid.good` for exactly that stack. This includes the accumulator
equation, the sponge relation and the typed wiring relation.

`Terminal.grid_checked` in `TerminalSound.lean` derives the signed packet
from these constraints. Its arithmetic proof checks the commitment, tree,
sponge, link and typed phases, followed by one ring batch and one opening
schedule. The packet proof checks the public key, ordered statements,
trace digest and signature and establishes exact `runSeq` replay.

`Terminal.wiring` supplies these facts to `Emit.certificate_of_wiring`.
The outer extractor emits `Wit.node A B J J` from the opened stack. This
step uses contractual acceptance of the signed children. The intermediate
extractor separately uses the actual oracle log.

To stage the complete Lean source dependency graph, choose an unused
directory and run

```bash
python3 -B "$u/package.py" "$run" "$out/staged" \
    --wiring TerminalWiring Packed674.Unified.Terminal.wiring
```

Staging checks imports and source limits. The release still requires a
clean certificate build with the prover assembly and a timed and secure
replay of the full stream.

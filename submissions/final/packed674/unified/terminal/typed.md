# Native terminal typed witness

The exporter uses the checked terminal layout and the same `rowsKG` matrix
as `TerminalMatrix.Cache`. The output is a setup artifact. The packed file
preserves the original order of every row, column, selector and coefficient.
The native witness generator reads either format.

From the repository root in the Nix development shell, use a staged Lean
directory containing `TerminalCells.olean` and the unified dependencies.
The commands below use the development paths from the verification run.

```bash
u=$(realpath submissions/final/packed674/unified)
t=$u/terminal
out=$(realpath .lake/674work/unified)
tree=$(realpath .lake/674work/unary/joint/cert/logs/cert/run.8Srzjx1b/work/tree)
(
    cd "$tree"
    export LEAN_PATH="$out/terminal:$out:$(lake env printenv LEAN_PATH)"
    ps -eo pid,etime,rss,comm --sort=-rss | head
    nice -n 19 lean -j1 -s524288 --run "$t/typed_export.lean" "$out/term-matrix.bin"
)
python3 -B "$t/typed_pack.py" "$out/term-matrix.bin" "$out/term-matrix.packed"
nice -n 19 bash "$t/typed-check.sh" "$out/typed-terminal" \
    "$out/term-matrix.packed" "$out/integrated-test" "$out/term-matrix.bin"
```

The measured raw and packed sizes are 50,592,840 and 5,842,874 bytes.
The Rust test expands the packed form and compares it byte for byte with
the raw file. Its optional final argument names that raw file. The export
includes 1,018 proof-of-work sources and 2,294 bit decompositions.
The opening reuses 20 of the latter sources in its separate draw-bit cells.

`Matrix::build` receives the unpacked physical words after `stack::write`
and the intermediate proof. It solves the scalar and paired constraints
and derives the 90 outgoing accumulator limbs together with the private
cells. It places the witness, reads all addresses back through `stack::view`
and checks all 2,104,722 matrix terms. It returns the 105 public header
words and the full virtual vector only if all rows pass.

A fixture **directory** is a negative test. It uses the real unified wire
and trace from the integrated test and a deliberately unrelated test key
and signature. The expected failures are exactly the four equations
binding the key in the trace to the public key, at row indices 79552,
79560, 79568 and 79576. This test passed including the packing round trip.

For the positive check, replace the fixture directory argument with a
**file** containing a signed unified proof under the matching service key.
The file path runs the full matrix check and then changes the public
statement, public key, digest and signature in four independent checks.
The negative test alone does not establish a successful signed run.

## Single-matrix sumcheck

Using `t`, `tree` and `out` from above, test the sumcheck independently
of the sponge reduction. Both cases use the full 20 row and 21 column
coordinates and the physical tower placement. One fixture uses a nonzero
three-row matrix. The other exercises the zero matrix coefficient, for
which the sumcheck endpoint and the scaled private claim must both vanish.

```bash
check_typed_phase() (
    cd "$tree"
    export LEAN_PATH="$out/terminal:$out:$(lake env printenv LEAN_PATH)"
    ps -eo pid,etime,rss,comm --sort=-rss | head
    nice -n 19 lean -j1 -s524288 --run "$t/typed_sum_check.lean" "$1" "$2"
)
for mode in --fixture --empty; do
    dir="$out/terminal-sum-${mode#--}"
    nice -n 19 bash "$t/typed-sum-check.sh" "$dir" "$mode"
    check_typed_phase "$dir" "$mode"
done
```

With a matching signed intermediate file at `$signed`, run the same
two checks against the actual terminal matrix. This path first builds the
full typed witness and checks every constraint.

```bash
nice -n 19 bash "$t/typed-sum-check.sh" "$out/terminal-sum-actual" \
    "$out/term-matrix.packed" "$signed"
check_typed_phase "$out/terminal-sum-actual" --actual
```

The phase sends 1,872 bytes and uses 62 challenge draws. The fixture
adds a closing bind to absorb the final unscaled plane. The production
`reduce` leaves that scalar pending for the next phase. The test stores
two independent direct evaluations of the virtual vector and its bit
planes in `typed-sum.check` so Lean can check the sumcheck endpoint and
the plane. Neither evaluation file nor the extra bind is part of the
submission proof. The test also checks the scaled private target against
the physical stack and rejects changes to a round message and the final
plane.

The real matching-key fixture from `signed5/proof-5.bin` passed the
2,104,722-entry matrix check and the independent Lean test above. The
test accepted 1,872 bytes and 63 ordered queries including its closing
bind. Both mutations were rejected. The transcript uses the direct
power-of-two threshold for each round. The legacy shape-B grind-chain
plan shares the header magic but has a different nonce schedule.

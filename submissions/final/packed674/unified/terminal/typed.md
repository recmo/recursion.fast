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

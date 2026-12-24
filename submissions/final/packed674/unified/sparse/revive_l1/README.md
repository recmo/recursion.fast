# First-eligible 17/11/9

The fast11 profile keeps the eleven130 wire and its first-layer bound.
The middle layer uses 8,388,608 points, degree 2,051, agreement 12,000
and 66 list bits. With pruning power 4 and a clipping allowance of
82,408 millionths the marked-family proof uses

```
r = ceil(8,388,608 × 2,052 / 12,000) = 1,434,452
N = floor((2^66 + 1) × 2,052^5 / r^5) = 442,014
```

The [last layer](../revive_l2/README.md) uses the same proof with its
own grid. Both use the entire evaluation domain as the prefix bound.
The first layer retains its three width regimes. Lean checks the raw
trial inequalities, the integer cells in every band, full coverage,
retained counts and the resulting draw thresholds.

To reproduce the 63 middle bands, use the unbundled eleven130
`carry/lean/PackedBandLayer1.lean` before applying this pass. Its SHA-256
is `b05c393101e2397fb733bec697d4b01e56813d4a60275e4b6ef7fbe4e36f9d4e`.
Run from the sparse directory with NumPy 2.5.4 and SciPy 1.18.1.

```bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B revive_l1/grid.py \
    "$source" 1 8388608 2052 12000 442014 82408 \
    --max-t 1940 --min-slack 12 --factors .56 .8 .42 .90 > regenerated.lean
cmp regenerated.lean revive_l1/PackedBandLayer1.lean
```

The release uses the checked-in grids. No optimizer runs during staging.
Use `UNIFIED_WIRE=fast11 UNIFIED_SEARCH=first UNIFIED_BUNDLE=compact`
with the native and Lean packaging scripts. Use `--fast 11` with
`audit_paths.py` after secure replay. The smaller middle domain 17/12/9
alternative is `fast12` and uses `--fast 12`.

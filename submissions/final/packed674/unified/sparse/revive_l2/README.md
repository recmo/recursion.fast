# L2 agreement grid for the 17/11/9 schedule

This grid keeps the 3,145,728-point domain, 131-degree limit, 70 list bits,
nine openings, and all proof offsets. It lowers the agreement threshold
from 1,238 to 1,000. With power 3 the rounded clipping allowance is
113,045 millionths. The count argument uses

```
r = ceil(3,145,728 × 132 / 1,000) = 415,237
N = floor((2^70 + 1) × 132^4 / r^4) = 12,056,222
```

The [draw repricer](../revive.py) includes the 21 + 20 extra positions.
A fresh uniform ticket passes with probability 1,053,867,546,472 / 2^64.
The expected search drops from 111.66 million to 17.50 million trials.
The 99th percentile is 80.61 million before batching. These estimates
cover only the last opening search, excluding all other oracle calls.

To regenerate in the Nix environment with NumPy and SciPy, set `source`
to the original packed L2 grid in the eleven130 staging tree. Use the
unbundled `carry/lean/PackedBandLayer2.lean` file before replacing the
ordinary covers. Its SHA-256 is
`efc07e5edc73f15e83b47bb09d2d7a5c92d8ebd439ec197f922fbd29d890cae9`.
Run from the sparse directory.

```bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B revive_l1/grid.py \
    "$source" 2 3145728 132 1000 12056222 113045 \
    --max-t 8500 --min-slack 12 --factors .58 .8 .42 .90 \
    > revive_l2/PackedBandLayer2.lean
```

The 40 bands cover the full grid of 2³⁰ frequency units. Limiting the
search to trials up to 8,500 keeps the largest exponent at 7,583.
This changes which proof of the bound is used. It has no effect on the
native opening protocol. Run [the common stage](../revive_l1/stage.py)
with `--l2` after the RS130 grid preparation to install both covers.

The linear program proposes weights. Lean checks the raw trial inequalities,
the integer grid cells, the full frequency cover and its budget using
[RS130Dual](../rs130/RS130Dual.lean). The stage that consumes this cover
must also prove the retained-count bound and connect the marked-family
witness to the last layer.

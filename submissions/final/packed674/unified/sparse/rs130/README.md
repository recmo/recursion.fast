# Width-sensitive first-layer proof

Run `python3 -B sparse/rs130/stage.py DIR/lean` on the original 17/11/9
tree after preparing its numerical grids and before bundling the Lean
modules. Use only one first-layer staging pass per tree. The independent
`sparse/rs/by_band.py` optimization for layers 1 and 2 is compatible.
The first-layer draw threshold, the opening allowance of 130,000 + 658
+ 20 and the corresponding native schedule are separate edits.

The supporting modules use the submission's `PackedMixture` library
to prove the width-sensitive bound with exact binomial probabilities.
`MarkedWidth.lean.inc` installs the bridge directly in the marked-family
section of `PackedBundle0320`. It reuses `MarkedFamily.shared` and the
actual embedding and word cardinality. The existing pruning argument
continues to cover layers 1 and 2.

Layer 0 retains the 2²³ coordinates, degree 32,773 and list cap 2⁶⁵.
Its width bound selects one sublist and prefix before applying any
trials. The three possible width regimes use independent grid covers.

| Width cap | Retained | Clipping allowance | Bands | Weighted cell evaluations |
| ---: | ---: | ---: | ---: | ---: |
| 65,548 | 7,162 | 0.081951 | 1 | 336 |
| 114,709 | 229,213 | 0.081951 | 4 | 1,926 |
| 8,388,608 | 8,131,372 | 0.038773 | 49 | 6,332 |

Each band charges 2⁻²⁶⁴. At most 64 bands per regime give a bound of
2⁻²⁵⁸ per regime, and the union of the three events costs at most
2⁻²⁵⁶. The proof allows overlapping events.

## Grid and verification

`PackedBandLayer0.lean` contains all trial data, 89 integer-weighted
terms from 29 distinct trials, the interval endpoints, and each
`decide +kernel` check. The offline search retuned the prefix charge
along with the other weights, tried eliminating individual trials, and
merged adjacent intervals when a common set of trials gave a cheaper
cover. It reduced the original 59 bands and 16,583 weighted cell
evaluations to 54 bands and 8,594 evaluations. The check computes
binomial numerators directly in natural numbers and verifies the sign
conditions needed for truncated subtraction. Each interval, trial,
budget and cover is checked by Lean independently of the search.

The targeted build checked all six new modules, `PackedBands` and
the full staged `PackedBundle0320` using one Lean worker. Isolated
`leanchecker` replay of the first-layer numerical grid took 4.16 user
CPU seconds. The 132,000 grid took 20.86 user CPU seconds in the same
cache. The five supporting modules together took 4.89 user CPU
seconds across separate processes. These targeted diagnostics exclude
the rest of the submission and do not establish a clean certification
time or a proof-size improvement.

## Release grid checks

The initial per-band variant passed incremental verification, but the
clean build terminated in this module when Lean could not create another
thread. The release evaluates each of the three width regimes in one
`decide +kernel` proof. All 54 rows and all cell and coverage tests
remain identical. The revised module passed the incremental build
through `Solution` and isolated `leanchecker` replay (5.96 user seconds,
2,409,748 KiB maximum RSS).

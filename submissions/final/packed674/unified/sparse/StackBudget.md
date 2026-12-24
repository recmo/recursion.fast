# A 20-bit terminal stack for #1053

[TerminalPlacement](../TerminalPlacement.lean) packs two 32-bit limbs per
64-bit K word. A 20-bit stack holds 524,288 words, or 128 pages of 4,096.
The [sparse mapping](README.md) already omits the 64 empty pages of the
21-bit allocation from the ordinary first-row payload. The remaining gap
is 64 live pages, or 262,144 words.

| Region | Live pages | Contents in K words |
| --- | ---: | ---: |
| Six Keccak checkpoints | 94 | 384,000 including 59 padding rows |
| Typed non-bit cells | 84 | 300,790 distinct matrix addresses |
| Packed bits | 2 | 8,192 allocated for 209,632 bits |
| Trace and signature | 9 | 34,875 + 597 |
| Signature input windows | 3 | 449 × 17 = 7,633 active |
| Total | 192 | 786,432 including page slack |

Of 2,501 real permutations, 2,052 hash the signed trace. The other 449
cover signature and statement work. At six states, the trace alone needs
307,800 state words plus its input. Even a perfectly dense layout with
all padding removed, including ideal bit packing, needs 722,321 words.
No removal of setup data or compression of the matrix file affects these
witness counts.

## Matrix substitutions

[stack_budget.py](stack_budget.py) decodes the native setup matrix, following
the UniTy002 delta encoding, and counts all 2,104,722 references. It checks
the two coordinates of each purely additive equation separately. After
XOR cancellation, keep only equations with one to three unit coefficients.
Solve for one private non-bit cell. Never eliminate a public or bit input,
and never use an eliminated cell on another right-hand side. Every selected
cell therefore has a direct expression in retained cells, also for
non-honest satisfying assignments.

| Maximum occurrences of omitted cell | Independent substitutions | Upper bound on change in matrix terms | Pages with 6 / 4 / 3 checkpoints |
| ---: | ---: | ---: | ---: |
| 2 | 54,991 | −116,247 | 169 / 138 / 122 |
| 4 | 57,435 | −120,043 | 168 / 137 / 121 |
| 8 | 58,028 | −120,496 | 168 / 137 / 121 |

The term bound combines equal addresses in the additive output of linear
rows after substitution and charges full expansion elsewhere. This would
require regenerating the checked matrix and its relation to the original
program. It is not a measured runtime improvement. The count assumes a
new dense numbering of retained non-bit addresses and leaves the other
14 pages intact. Address remapping may increase the cost of evaluating
weights. The extractor and all consumers outside the matrix must use the
same reconstruction. It is also possible to keep the original logical
matrix and reconstruct omitted values through a linear view, at the cost
of a corresponding transpose on weights.

## Options

* With three checkpoints, state storage takes 47 pages. This leaves 67
  typed pages after the other 14. Compacting the 300,790 used addresses
  and eliminating 26,358 suffices. The two-use substitution set leaves
  245,799 words, just over 60 pages. The result uses 122 pages and leaves
  24,576 words in six whole spare pages.
* Four checkpoints with the same substitutions need 138 pages. One way to
  fit is to reduce the trace from 278,999 to at most 234,870 bytes, keeping
  other costs fixed. This permits 1,727 trace blocks plus 449 other blocks,
  54 state pages, eight trace/signature pages, 61 typed pages and five
  bit/window pages. Trace changes also alter typed verification in practice.
* Two checkpoints nearly fit even without changing typed placement, but
  span twelve rounds apiece. This is the least attractive direct extension
  of the current sponge reduction for proof size.

The [sponge reduction](../terminal/sponge.md) checks four rounds per
segment with three sumcheck layers. Extending the same forward/backward
strategy to eight rounds would add four ordinary layers. At 14 instance
coordinates, nine lane coordinates and four endpoint scalars, that is
4 × (2 × 14 + 3 × 9 + 4) × 16 = 3,776 bytes. Losing one instance coordinate
in the existing three layers offsets 112 bytes, for about 3,664 net bytes
before nonce and other changes. Six rounds per segment give about 1,776
net bytes by the same calculation. These estimates assume a 14-coordinate
instance layout and unchanged endpoint strategy. The full terminal opening
must be repriced, including loss of sparse zero columns. Fitting the stack
by itself does not establish a smaller proof.

## Reproduction

    sp=submissions/final/packed674/unified/sparse
    matrix=.lake/674work/unified/compact42/native-v4/asm-accelerated/src/terminal/matrix.bin
    nix develop --command python3 -B "$sp/stack_budget.py" "$matrix"

The local compact42 and compact40 matrix blobs both have SHA-256
ae43231f6a3f2b7a933ab32be8e70c3f64b3ebb3a8d23b11d3c6ccb5d608760d.

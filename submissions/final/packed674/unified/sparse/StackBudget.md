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

## Four checkpoints after the first elimination pass

[checkpoint_screen.py](checkpoint_screen.py) reads the signed five-step
fixture and the reduced matrix with its original column IDs. It finds
16,470 additional independent substitutions using additive equations
with at most five unit terms per coordinate. Reconstruct these cells first,
then the 54,991 cells from the original pass. The second pass allows up to
four inputs per XOR and has no reference cap. Its raw expansion estimate
is −36,817 terms before cancellation. It does not measure distinct cached
patterns. There is no new compiled matrix or certified extractor yet.

| Region | K words | Derivation |
|---|---:|---|
| Four checkpoints | 252,800 | 4 × 25 × 2,528, including 27 dummy rows |
| Typed cells | 229,329 | 245,799 − 16,470 |
| Bit planes | 8,192 | Unchanged |
| Trace and signature | 29,259 | 28,662 + 597 |
| Input windows | 3,100 | 399 × 6 + 32 × 17 + 18 × 9 |
| Total | 522,680 | 1,608 words free |

This assumes dense packing across region boundaries. Each region rounded
separately would exceed 128 pages. The 397 alignment gaps in the prior
tile experiment would fit, but the new placement needs its own benchmark.
Retain all variable input lanes and restore the known padding in WOTS,
Merkle and statement blocks. Reuse the last zero-input state for virtual
rows. The stride changes endpoint indexing, placement and weights.

The signed trace still costs 2,052 Keccak permutations. Its physical
representation omits 1,585 fixed lengths and 1,157 chain prefixes of
32 bytes that repeat the preceding answer. The script restored the full
279,000-byte tagged stream exactly on the fixture. The verifier must
derive lengths from the checked schedule and enforce these aliases.
The extractor must output the original trace twice. No assumption about
the oracle answers or the signature can replace exact replay.

With six checkpoints and the original stride, the same storage costs
653,880 words. This fits 160 pages with 1,480 words to spare. At 17 first
openings the next 16-byte suffix saves 272 bytes. This is the preferred
first prototype. Verify cache locality, endpoint weights, extractor size
and timing before committing to a smaller stack.

### Incoming WHIR sensitivity

The trace includes 94,464 bytes of tree reduction, 79,272 and 34,560 of
opening replay, and 70,703 elsewhere. Each current first-level draw costs
2,936 bytes and each second-level draw costs 1,728, excluding draw-chain
changes. With four checkpoints, 56 typed pages, one window page, two bit
pages, separate page rounding and no trace aliases, a cut of 9,313 bytes
reaches 2,432 padded rows. With six checkpoints the cut is 113,761 bytes.

[checkpoint_price.py](checkpoint_price.py) screens two-level folds 7–8
and 4–6 at cap 64, keeping the query exponent proportional to the log
inverse rate times the draw count. It assumes an ideal 97-lane embedding
at fold 7. The best trace cut in each row uses folds 7/6. The estimates
include the residual coefficients and exclude chain and circuit changes.

| Domain logs | Draws | Estimated trace cut | Encoded leaf bytes vs original |
|---|---|---:|---:|
| 22/20 | 31/20 | 2,072 | 0.61× |
| 22/22 | 31/17 | 5,936 | 1.07× |
| 24/20 | 24/20 | 13,160 | 2.00× |
| 24/22 | 24/17 | 17,024 | 2.46× |

Larger domains need a new admission proof, new lane map and fresh secure
timing. Folds 7/6 also double the second opened row width, so the typed
cost cannot be assumed constant. The storage approach avoids this risk.

### Terminal size screen

The screen keeps the #1053 domains, masks, price and nonce envelope,
and permits at most 110 million expected trials, roughly the baseline
mean. It reuses the balanced fold accounting, with one fewer initial
variable at 20 bits. At 3/4/4 the first row is 128 bytes and the tail
still has 128 coefficients. At 4/4/4 the first row is 256 bytes without
sparse suffixes. Estimates exclude changes to front nonces and other
wiring. The added sponge fields follow the calculation above.

| Layout | Folds | Draws | Estimated mean bytes |
|---|---|---|---:|
| Six states, 169 pages | 4/4/4 | 17/11/9 | 39,862 |
| Six states, 160 pages | 4/4/4 | 17/11/9 | 39,590 |
| Four states, 20 bits | 3/4/4 | 17/11/9 | 40,582 |
| Three states, 20 bits | 3/4/4 | 17/11/9 | 42,470 |

Even optimistic linear scaling of the agreement with dimension gives
39,290 bytes at 4/4/3 and 15/10/9, with modeled secure final mean 18.97 s
and p99 23.07 s. Square-root scaling gives 40,844 at those folds and
16/11/9. These are sensitivity cases. Neither scaling is proved. The
timing model holds #1053 fixed work constant and cannot predict a changed
circuit. Even the reference schedule has a modeled mean of 22.39 s on
this calibration despite passing on its official draw.

Run after [the elimination experiment](Elimination.md#reproduce), with
`out` pointing to its output directory.

    nix develop --command python3 -B "$sp/checkpoint_screen.py" "$w/signed5/proof-5.bin" "$out/placed/logical.bin"
    nix develop --command python3 -B "$sp/checkpoint_price.py"

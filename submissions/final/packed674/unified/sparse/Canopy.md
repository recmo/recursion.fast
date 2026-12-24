# Canopy as a Merkle replacement

This is a screening model for the first commitments of [#1053](../Release1053.md).
The underlying relation, domain geometry, commitment order and signature protocol
stay fixed. Only the authentication layer changes. The model follows the cut
and residual claim in Baweja et al., *Vector Commit-and-Reduce Schemes*,
§6, Figures 3–4. The recursive closure below is a proposed cost proxy. The
paper's §9.2 benchmarks use different codes and parameters.

## Results

The default sweep generated 14,440 rows. The smallest modeled mean sizes
passing the timing screen all use 18/12/9. They include an uncompressed
256-byte 18th row following fast_schedule18.py. Times are projected seconds
for secure step 16 and projected milliseconds for the signed verifier.

| Placement | Residual code | Bytes | Secure p95 | Verifier | Intermediate trace bytes | Pages |
|---|---|---:|---:|---:|---:|---:|
| Unchanged | — | 41,678 | 19.598 | 62.62 | 278,999 | 192 |
| Terminal L0 | WHIR | 53,512 | 19.598 | 63.99 | 278,999 | 192 |
| Terminal L0 | BEEP | 48,615 | 19.598 | 63.86 | 278,999 | 192 |
| Intermediate | WHIR | 41,950 | 19.649 | 62.62 | 306,333 | 203 |
| Intermediate | BEEP | 41,950 | 19.800 | 62.62 | 296,613 | 198 |
| Both | WHIR | 53,784 | 19.649 | 63.99 | 306,333 | 203 |
| Both | BEEP | 48,887 | 19.800 | 63.86 | 296,613 | 198 |

The terminal BEEP choice keeps 18 bottom levels, leaving 32 roots. Its
bottom multiproof alone costs 9,963 bytes versus 9,871 for the entire old
L0. New trees pay full 32-byte labels. Fold one bit, open 60 two-symbol
rows from 128 positions and send 16 final coefficients. WHIR folds two
bits, opens 70 four-symbol rows from 128 positions and sends eight
coefficients. The tiny domains and high query fractions indicate that the
search prefers doing as little as possible with Canopy. These parameter
choices have no certified list bound.

For the intermediate, both keep seven of eight quaternary levels. WHIR
folds three bits and queries 21 rows of a 2^18 domain. BEEP folds three
and queries 12 rows of a 2^20 domain. Both send 32 coefficients. Even
deleting all eight original path levels for free saves only 36,288 trace
bytes and leaves 182 pages. The next column saving needs 176 or fewer.
This rules out a final size win from shortening those paths alone under
the current padding and fixed typed layout.

No winning schedule chose an additional Canopy cut. Forcing two cuts
with free incremental verifier work gives 60,904 bytes for terminal WHIR
and 54,753 for BEEP. With the default verifier slope no forced terminal
variant in the sample passes. At zero slope with optional recursion the
corresponding minima are 50,632 and 48,615. Increasing maximum depth to
three did not improve those minima.

The unchanged 17/11/9 control averages 40,134 bytes with a modeled 29.93 s
p95. The official sample was 40,337 bytes and 18.278 s. At 18/11/9 the
mean is 40,894 bytes, secure mean 18.81 s and p95 21.53 s. Removing about
1.53 s of fixed secure work would put that control near the 95% screen.
The 18/11/10 estimate misses by just 0.008 s, well within model uncertainty.

## What was retuned

* Scan all eight combinations of 17–18, 11–12 and 9–10 draws. Retain the
  existing #1053 domain sizes and thresholds for each draw calculation.
  Sample each possible cut leaving more roots than draws and removing at
  least one authentication level. Keep the existing 64-root inner cap
  footprint in the header even for a binary replacement.
* A cut transmits the touched roots, one out-of-domain value and two
  field elements per root-index bit for the reduction. Use 32-byte field
  elements. Reuse bottom binary multiproofs and replay bottom quaternary
  paths individually. Existing 29–31 byte label accounting applies only
  to unchanged trees. Each residual has its own commitment before subsequent
  challenges. No free authentication against a later tree is assumed.
* For 2^k roots, fold f = 1 through min(5,k) bits into rows of 2^f
  symbols. Try expansion 2^r for r from 3 to 16 with h = k-f+r at most
  23. Price q rows and their paths, two scalars per fold bit and one
  evaluation. Then either send 2^(k-f) coefficients or fold again using
  a fresh commitment. Any new tree may itself use Canopy up to the depth
  limit. The terminal uses binary multiproofs. Inner residuals can also
  use four-way trees with a 64-root cap. Plan notation C18 means 18
  bottom bits. The string 5:1/7/60B means k=5, f=1, h=7, q=60, binary.
* WHIR uses ceil(134 / (r/2 - log2(1.05))) draws following the paper's
  approximate agreement radius. BEEP uses ceil(134 / (0.75 r)) as a
  rough extrapolation of #1053's effective agreement exponents. No extra
  grinding is assumed for residuals. The 134-bit target is a modeling
  allowance. Neither expression establishes the contractual error. A
  real implementation needs field, batching, list, binding and extraction
  proofs and a bounded machine decoder. No existing certificate transfers.
* Dynamic programming minimizes bytes or trace and samples alternative
  prices of 32 and 256 bytes per extra verifier call, or 5,000 and 50,000
  trace bytes per service second. This samples a frontier and can miss
  feasible combinations. Only the two first commitments are candidates.
  The original WHIR/BEEP folds, later domains and other proof payloads
  remain unchanged.

## Timing assumptions and limitations

Use the [calibration](../Calibration1053.md) and its fixed secure estimate.
Convolve three independent geometric batch counts, including equal ticket
probabilities. The 95th percentile is a planning choice. The runner checks
one draw against 20 s. Price net new keyed permutations at 19,039,591/s
on both runs as a rough proxy. Timed work starts at 16.612 local seconds
plus 2.01854 s per 108.16 million trials, scaled by 0.55 before adding the
new hash estimate. The verifier starts at 37.51864 local ms, adds an
illustrative 5 microseconds per extra outer call and scales by 1.66.
Only the baseline is calibrated. The slope, new encoding, field arithmetic,
extra circuit rows and service overlap are unmeasured. The default adds
zero extra arithmetic time and zero extra typed pages. A 63.99 ms result
has no meaningful margin. No clean build, kernel budget, replay or badge
acceptance follows from this screen.

The trace proxy charges 40 bytes per query beyond its input and 32 bytes
of chaining per transcript call. Changes in live pages move the packed
proof by 272 bytes per 16-page column. Changes to packing, nonce spill,
query framing and typed tables would need engineering checks. The model
does not price a redesigned 20-bit stack.

## Reproduce from the repository root

    sp=submissions/final/packed674/unified/sparse
    nix develop --command python3 -B "$sp/test_canopy.py"
    nix develop --command python3 -B "$sp/canopy.py" --csv /tmp/canopy.csv
    nix develop --command python3 -B "$sp/canopy.py" --force --us 0
    nix develop --command python3 -B "$sp/canopy.py" --depth 3 --us 0
    nix develop --command python3 -B "$sp/canopy.py" --extra-s 0.3 --extra-ms 0.5 --extra-pages 4

## Joint rate tuning and batching sensitivity

The original sweep above held the input domains fixed. The second sweep
changes all five rates and shares a single secure-step budget. Terminal
domains use 2^18-position groups, 16–32 groups for L0 and L1 and 8–16 for
L2 on a sparse grid. Intermediate log domains move by −4, −2, 0 or +2.
The default keeps the absolute terminal agreement counts from #1053 and
rescales inner draws inversely with log expansion. These are hypotheses,
especially for enlarged domains. Vary the exponents to test alternatives.
The fixed projection scales half the local secure preparation, CRT, leaf
and upper-tree times by relative domain size and 0.73. The intermediate
uses half the change in keyed permutations at the service calibration rate.
The rest stays fixed. Timing overlaps and extra typed rows are unknown.
Only secure p95 and the verifier proxy are screened here. New nonce layouts,
timed runs, alignment, degree and list bounds all need separate validation.

With independent closures, every sampled cut costs more than its matched
Merkle tree. The best plain mean under the default assumptions is 41,124.5
bytes at 28/18, 32/11, 14/9 (groups/draws), 20/36 and 16/32 (log domain/draws).
Under full linear scaling the plain estimate falls to 40,957.8 bytes.
This sensitivity alone is larger than many of the observed differences.

For batching, align the cut roots with the following code in columns of
2,048, 128 or 512 digest symbols for L0, L1 or J0 respectively. L2 and J1
have no following tree in their argument. Charge the later draws for all
columns, one evaluation per column, touched roots, two scalars per
sumcheck round and one final scalar. Give the residual the entire later
folding tail for free. Each pair uses its smallest byte or trace cut.
The share parameter removes a fraction of the residual authentication cost
and interpolates between separate and fused leaf hashing. It is a break-even
calculation. No protocol achieving fractional or full sharing is known here.

| Extra authentication eliminated | Plain | L0 only | L0 and J0 |
|---|---:|---:|---:|
| 0% | 41,124 | 46,355 | 46,355 |
| 90% | 41,124 | 40,425 | 40,425 |
| 100% | 41,124 | 39,766 | 39,495 |

At 28/18 into 32/11 the L0 cut keeps 11 bottom levels, giving 3,584
roots padded to two columns. The matched wire change is +5,230 bytes
with separate paths and −1,358 with fused paths. Break-even is 79.38%.
L1 costs at least 305 extra bytes even at full sharing on this grid.
At full sharing the combined winner has 19.962 s projected secure p95
and 61.48 ms projected verification, with 30/18, 32/11, 14/9, 20/36,
22/17. The last 38 ms of replay margin is too small to rely on.

The first commitment must bind its roots before the challenge producing
the next folded oracle. Opening the same positions in two independent
trees still requires both authentication proofs. To justify the fused
estimate one would need a binding commitment to the early data that
supports the challenge-dependent extension and cheap joint openings.
Simply including the old roots in later rows does not show consistency
with the earlier commitment. The estimates also assume compatible fields,
joint decoding and an adequate later draw bound. None has been proved.

    sp=submissions/final/packed674/unified/sparse
    nix develop --command python3 -B "$sp/canopy_rates.py" --elasticity 1
    nix develop --command python3 -B "$sp/canopy_batch.py" --share 0.9
    nix develop --command python3 -B "$sp/test_canopy_rates.py"

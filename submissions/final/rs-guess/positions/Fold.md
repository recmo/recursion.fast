# A 128-page terminal stack at the full-length rate

**Recommendation.** Keep the intermediate public-position 7/6 profile at
heights 22/20, 31/20 queries and 20/20 grinding. The tuning sweep found
no six-checkpoint layout that met both the size and extractor cost screens.
A five-checkpoint prototype fits this profile in **127 pages**. It needs a
new sponge reduction. The scored entry, its fallback and its final RRS
remain unchanged. No signed benchmark or score is claimed.

## Which fold to drop

The [earlier capacity calculation](Bench.md#removing-one-binary-fold-at-fixed-nominal-rate)
halved both the per-lane length and the evaluation domain. For a 20-bit
stack there is a simpler way to maintain the full-length reference rate.
As in the [prior fold screen](../../packed674/unified/sparse/StackBudget.md#terminal-size-screen),
take three binary folds at L0, four at L1 and four at L2. Four 32-bit
limbs per coefficient leave 18 coefficient bits. The successive low
lengths are 32,768, 2,048 and 128. L0 still uses a domain of 2²³ points,
giving nominal rate 1/256. Each row has eight 16-byte entries. This
uses every lane, so the existing nonce packing in the zero suffix
must change. Keeping one lane empty would lower capacity to 112 pages.

This change saves 16 bytes per L0 opening against nine full-length
columns, or 272 bytes for 17 draws. That is a payload difference only.
A fifth round per sponge segment could add one ordinary sumcheck layer,
about (2 × 15 + 3 × 9 + 4) × 16 = 976 bytes using the existing endpoint
method. Four segments have length five and one has length four. Handling
the shorter segment, inactive rows and the inverse last round needs a
new argument. Neither estimate includes nonce changes, recovery, path
variation or re-pricing the tickets. There is no evidence of a smaller
complete proof from the checkpoint change alone.

## Intermediate sweep

[Results](tuned.csv) cover 11 generated public-position matrices. Shape
fields are h1, q0, q1, g0, g1, mode, h0, second fold. First fold is seven.
All rows use the same 97 active lanes. The generator rebuilds both
opening schedules, the final polynomial, sumcheck offsets, row widths,
public evaluation forms and chain lengths. The 22/20 control has a
[real intermediate replay](Bench.md). The other shapes use synthetic
oracle draws and exact schedule lengths. Their proof and trace sizes
are calculated, without running a native prover for those shapes.

| Heights | Folds | Queries | Grind | Trace bytes | Blocks | Typed | Six-state pages | Modeled M permutations | Fixed fuel proxy, trillions |
|---|---|---|---|---:|---:|---:|---:|---:|---:|
|22/20|7/6|31/20|20/20|277143|2038|143558|136|39.1|119.7|
|22/20|7/7|31/18|20/22|287047|2111|145080|140|50.7|142.1|
|22/22|7/5|31/18|20/21|274543|2019|143186|135|54.9|140.9|
|22/22|7/6|31/17|20/19|273279|2010|143180|135|65.9|188.1|
|22/22|7/6|30/17|24/19|271047|1994|142926|134|81.6|188.1|
|23/20|7/6|27/20|21/20|272967|2008|142587|135|68.2|238.0|
|23/22|7/6|27/17|21/19|269103|1979|142174|134|94.9|306.4|
|24/22|7/6|24/17|21/19|262047|1927|141395|131|150.8|561.9|
|24/24|7/5|24/15|21/24|260071|1913|141201|131|225.8|661.6|
|26/26|7/5|20/14|20/18|254479|1872|140168|129|829.0|3078.4|
|26/26|7/6|20/13|20/20|250831|1845|139916|128|1031.1|4098.3|

The measured typed counts include the 2,046-word layout allowance.
The six-state page figures combine measured matrix and stream sizes
with a **dense layout model**. Round the state stride up to eight
including one dummy, then charge 150 words per row, 450 × 17 inputs,
597 signature words, 4,096 bit words and the compressed stream and typed
cells. The gap column is excess over 524,288 words. Negative means spare.
The 7/7 schedule would need a larger stride than master.

The WHIR tradeoff is limited by the size of the rest of the trace.
At 22/20 the opened rows and paths cost
31 × (776 + 40 + 8 × 168) + 20 × (1024 + 40 + 7 × 168) = 111,760 bytes.
The tree reduction alone costs 94,464 bytes. At 22/22, changing the
second fold from six to five cuts the leaf payload but doubles the
low polynomial length, adds a draw and grows the net trace by 1,264
bytes. At 22/20, increasing it to seven doubles the leaf width.
Only the largest tested domains recover the remaining six-state gap.
The smallest schedule by trace saves 193 blocks and 3,642 typed
words versus the 22/20 control. Its 26/26 commitments would process
over a billion expected keyed permutations before other prover work.
The permutation model charges leaves, internal nodes and expected
position grinding. It excludes FFTs, signatures, service costs and FFT
storage. The timing columns measure isolated sparse products.

[Fuel.lean](Fuel.lean) and [the output](fuel.txt) use 4+3 low descent
groups and either one or two high groups. They retain the old charges
for front, expansion and output. These are screening estimates.
The fixed budget for the entire extractor is 281.475 trillion. Even
splitting the high descent, 26/26 at 7/6 needs 3,358.6 trillion in the
proxy. At 23/22 the split estimate is 272.0 trillion, but the code
grows to 149,672 statements from 125,742, well beyond the existing
whole-program spare margin. The 22/20 single high group costs 127,726
statements. All estimates have slope 2,548. Address layout, transport,
the terminal extractor and full size and fuel proofs are outstanding.

## Compression and layout tests

[reduce.cpp](reduce.cpp) canonicalizes terms and solves either coordinate
of a linear row when one factor is fixed. It uses field inversion for
non-unit coefficients. Each pass protects pivot dependencies and writes
the inverse projection. Caps 4, 4, 16 and 64 bound the number of sources
per typed substitution. A final cap-one pass on the stream permits
only constants and other stream words. Across all profiles each of
the five passes reproduced all four selectors on three random vectors.
A separate adjoint test checks the final sparse products. These tests
do not establish that the pivot equations hold on all accepted inputs.

The five-checkpoint trial uses the **first two typed passes only** and
keeps stride 2,560. On the real reveal, [trace_check.py](trace_check.py)
recovered every byte of the tagged trace from 26,519 stored words,
eliminating 8,124. The trace still costs all 2,038 permutations.
[checkpoints.rs](checkpoints.rs) saved rounds 5, 10, 15, 20 and 24,
matched all 2,560 output states to the reference permutation, checked
the trace digest and round-tripped the eight-column address map.
The 450 other windows are synthetic and the signature, typed and bit
regions use labels. There is no signed witness projection yet.

| Region | K words | Aligned pages |
|---|---:|---:|
|Five checkpoints|320000|79|
|Private windows and parent|7650|2|
|Stream and signature|27116|7|
|Bits|4096|1|
|Typed including allowance|154331|38|

The final occupied offset plus one is 518,875. That leaves 5,413
words, including the last whole page. [Checks.lean](Checks.lean)
checks these capacities and the scalar pivot identity.

[Tune.lean](Tune.lean) and [tune.py](tune.py) kernel-check both
level checks, list, OOD, query, lambda and FS length conditions at the
existing intermediate allocation for all 11 profiles. The 22/20 reveal
still costs 59 bytes and nine extra oracle requests. The [binding and
fallback obligations](README.md#soundness-and-integration-boundary)
remain. A new complete proof must cover all public draws and pivot
choices, the shortened fold schedule, all branches of qV, soundness
at 128 bits, and the general fallback for arbitrary signed children.

## Reproduction

Use the [staged Lean environment](README.md#reproduction) in the Nix
shell. Set JOINT_DIR to the absolute [benchmark directory](Bench.md#reproduction)
with full/target/release/deps and the actual reveal matrix to include the
real replay and checkpoint test. Leave it unset for the synthetic sweep.

```sh
bash submissions/final/rs-guess/positions/tune.sh "$PWD/.lake/whir-tuning"
```

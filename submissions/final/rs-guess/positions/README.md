# Public positions for intermediate plain FFT RS WHIR

See [the 14/11/9 opening, shared arithmetic and parity benchmarks](Opening76.md) for the current verifier work.

See [the AVX2 package and validation instructions](Release76.md) for the private entry and the two separate experimental provers.

See [current Lean proof status](Proof76.md), [native AVX2 results and keyless replay](Native.md), [the earlier offline comparison](Signed.md) and [the work list](todo.md).

See [the five-checkpoint paired trial](Paired.md) for measured sponge and opening sizes.

See [the 128-page investigation](Fold.md) for the 3/4/4 schedule, new compression tests and five-checkpoint layout.

See [native benchmarks](Bench.md) for the later 7/6 prover, Lean replay and full-domain RRS runs.

Prototype against master f4fda1ac51f9e2b67237a468895f8d51bbf236a4, using the
[packed submission](../../packing.md) stage. Only this experiment changes.
It leaves the scored entry, final RRS protocol, claim and general fallback
untouched. No ARS or PRS dependencies.

**The first public matrix takes 155 pages with release compression.**
144 is attainable on the test inputs with two additional elimination
passes and denser bit storage. This measures a layout, not an accepted
proof. The biggest predicted prover saving is already available with
private positions by changing the folds.

## What was built

[Matrix.lean](Matrix.lean) generates the actual sparse selectors with
Matrix.solve, Gsp.okBX (before expansion) and V.rowsKG. Mode 0 uses
master's program. Mode 1 changes the folds from 8/5 to 7/6, keeping
private paths and evaluations. Pairing adjacent lanes moves bit 14
into the row index, leaving 49 node and 48 tree lanes. This changes
the two leaf widths from 1552/512 to 776/1024 bytes and the final
polynomial from 517 to 518 extension coefficients. The new child
header uses version 3 and binds the shape. Odd second heights use
five cap bits and keep four cap chunks, with space for 32 unused
roots. Those cases would need native support for odd heights.

Mode 2 additionally does the following.

* Pack the first two position answers in level order, little endian,
  omitting bits [192−g,192) of each answer. Reject extra bytes and
  nonzero padding. Each level uses floor(128/h) positions per digest,
  extracted from low to high without crossing digest boundaries.
  For 31/20 openings this takes 7+4 answers. The two initial answers
  cost (512−40)/8 = 59 bytes. The remaining 6+3 queries use the
  previous full digest as the 32-byte input to the same oracle.
* Constrain **all 44 words** at ansLane6(plan,pd0+j) to the expanded
  answers. Keep direct table, length, seed and signature checks.
  Select each child by the next two position bits and the cap by the
  remaining bits. This removes private selectors and position gadgets.
* Use linear α+βx for each fold weight and 1+(1+Wᵢ(x))yᵢ for glue
  factors. Expand temporary PUB references in both coordinates into
  dot products on signed message lanes. Level zero uses seven high
  terms, level one uses 512 low and six high terms. High terms have
  the normalized vanishing factor. The script checks exactly two
  replacements per position. Unrelated transcript Horner checks remain.

The test fixture masks grinding bits in deterministic first digests,
runs the OProg on a fixed test oracle and cross-checks each continuation
against a separate keyed Keccak calculation. It does not mine nonces
or produce a signed child.

## Counts and sweep

[results.csv](results.csv) gives every count and local timing. Shape is
second height, q0, q1, g0, g1, mode. First height is 22 throughout.
Typed counts include the 2,046-word private layout allowance. The last
two columns below are spare K words at 144 aligned pages and **modeled**
millions of keyed Keccak permutations per intermediate commitment pair
including expected position grinding.

| Mode | h1 | q | g | Release typed | Release pages | Twice reduced typed | Aligned pages | Spare | M perm |
|---|---:|---|---|---:|---:|---:|---:|---:|---:|
| Master |20|27/20|21/20|247845|169|204999|157|−49351|62.22|
| Private |20|31/20|20/20|247160|169|202813|156|−47165|39.15|
| Public |20|31/20|20/20|190779|155|154601|144|1047|39.15|
| Public |21|31/19|20/16|190654|155|154467|144|1181|47.25|
| Public |19|31/22|20/20|191097|155|154860|144|788|34.60|
| Public |20|32/21|17/14|191254|155|154975|144|673|37.20|
| Public |18|31/25|20/18|191517|155|155230|144|418|31.54|
| Public |20|31/21|20/14|190949|155|154734|144|914|38.11|

[census.py](census.py) applies the release two-use substitution rule
and materializes the reduced matrix. The master control reproduces
300,790 raw cells, 245,799 kept and 1,988,475 terms. The first public
case gives 242,731 raw, 188,733 kept and 1,782,914 terms. Counts include
98 redirects and 974 pairs by allowance only. The kernels exclude the
5,844 additional accumulator terms from the private layout.

[linear.py](linear.py) uses the constant one and active gate columns.
For a row with one multiplicand fixed to zero or one, either base-field
coordinate yields a linear equation. Pick a unit pivot with at most
four other terms, protect its dependencies for that pass, then substitute
through every selector over GF(2⁶⁴). Save the inverse map. The first
public case drops to 165,217 then 154,601 words. [check.cpp](check.cpp)
compares all four products with restored inputs on three deterministic
random vectors for each extra pass. This checks substitution, leaving
the proof that satisfying inputs obey the pivot equations open.

[placement.py](placement.py) tests an inverse address map on unique
word labels and all 13 × 16,384 bit addresses. The first public trace
has 1,624 queries and 277,143 serialized bytes, or 34,643 K words with
the T tag. The signature takes 597 more. 2,038 trace permutations plus
449 private windows and one parent use 373,200 state words. Six states
of 25 lanes at padded stride 2,560 use 384,000 words. Keep 94 pages
for states, two for 450 × 17 inputs, nine for stream and signature,
one for bits (two 13-bit groups per 32-bit limb), and 38 for typed
data. This uses 588,777 of 589,824 words including alignment gaps.
The CSV also records an idealized dense estimate and a separate
first-pass layout with a shorter stride. Neither is used for the
144-page claim. A packed witness and its tower conversion remain to test.

## Cost interpretation

Each leaf costs floor((32+width)/136)+1 permutations. Each four-way
internal node costs two, with (2^h−capRoots)/3 nodes. Add 2^g0+2^g1
expected one-block trials. This excludes FFT work, other challenges,
service traffic, signing and recursion. Public routing contributes no
saving to this model. The nine continuation queries are outer work.

A smaller 8/5 change takes 28 instead of 27 first-level openings and
17 instead of 21 grinding bits. This costs 2,320 intermediate bytes
and saves 1,966,080 expected trials (60.25M total). Only the changed
query and lambda inequalities were checked for this control.
The subsequent [batch analysis](Bench.md#security-scope) raises the first agreement threshold to 373,500.
[search.py](search.py) screens round witnesses and opening/grinding
tradeoffs. Six public points were built. 22/18 minimizes modeled hashes
among those measured but leaves only 418 words and has the largest
second evaluation batch. 22/20 with 32/21 trades 374 words of the
original margin for about 1.95M fewer expected trials.

[kernels.cpp](kernels.cpp) measures forward (prover) and transpose
(verifier) sparse products on synthetic vectors, including clearing
the output, with 13-sample medians and an adjoint test. These are
standalone PCLMUL C++ kernels. [Dynamic.lean](Dynamic.lean) and
[native.py](native.py) isolate reveal, nine Keccaks, routing indices
and coefficient generation with checksums, using 17-sample medians
from leanc -O3 with precomputed constants. This excludes patching,
matrix generation, elimination, sumchecks, FFTs and the badge.
Do not add those kernel times to published verification times.
The first public case took 8.48 ms forward and 10.50 ms transposed
after both extra passes, versus 8.83 and 11.42 ms for master with
release compression. Native public preparation took 1.37 ms.

### Proof bytes and score projections

Intermediate sizes come from the schedule and exact wire arithmetic.
The fold counts sum to 13. One fewer high coefficient offsets one
more final coefficient. Only row and path payloads change, each
opening costing its row width plus 96 bytes per four-way level.
The first public case gives 161,872 proof bytes and a 443,807-byte
signed file versus 166,408 and 450,199 on master. These are calculated
lengths. The later native trial verified both unsigned intermediate proofs and traces.

The [published local run](../../packing.md) took 880.550 s with
35,845 proof bytes and a 35.232 ms badge median. Those are historical
reference numbers. At matched path and tag sizes, ignoring any new
metadata, the first schedule gives the following *projections*.

* Keeping the entire terminal wire adds 59 bytes, reaching 35,904.
  To break even the stream must save over 1.44 s.
* Keeping the [shortened lengths](../Placement14.md) takes at least
  ceil(294912/24832) = 12 columns for 144 pages of paired words.
  At 15 L0 draws, removing two columns saves 480 bytes before reveal,
  projecting 35,424. Even 156 pages need only 13 columns by capacity,
  so the simpler private control deserves a paired stream run.
* Nine columns require 32,768 rows. At unchanged draws the L0 payload
  would shrink by 1,200 bytes but the residual grows from 97 to 128
  coefficients (+496 bytes). The longer degree needs fresh ticket,
  opening and path analysis. This is **not** a nine-column score at
  the current parameters.

## Soundness and integration boundary

[Checks.lean](Checks.lean) uses kernel reduction for both levelCheckB
calls on each public schedule. It checks the fold allowance (60,640
at 16 grinding bits), list gap, OOD pair and lambda bounds, FS lengths
and the integer inequality
`2048 (A−1)^q 2^128 ≤ 1895 (2^h)^q 2^g`. This retains the intermediate
1895/2048 allocation of the 128-bit ledger. These are local obligations.
A new certificate must establish the full logCap 2^120 accounting,
including collisions, other branches and terminal 1600/295 split.
No additional independent entropy is credited to the reveal.

The Lean proofs cover the public fpV dot product, glue identity,
two-bit slot, fast field multiplication, grinding-bit restoration,
chain lengths and query bound, a conditional substitution lemma and
packing arithmetic. Integration still requires the following work.

1. Commit a distinct format, shape and canonical reveal in the outer
   transcript before any challenge depending on the matrix. The child
   header alone cannot do this. Extend trialVerifyWith's initial
   q0Q / header chain, parser and extractor consistently, including
   length separation. Use the same OProg and query log throughout.
   Show the matrix is determined before the relevant challenge in
   the adaptive security proof. Avoid a union bound over possible seeds.
2. Prove byte parsing, position slicing, child path and cap equalities,
   and all answer links against Open4Q and opening_after. A signed
   runSeq need not be consistent with a function oracle, even on
   repeated queries. Only matching chains qualify for this fast path.
   Keep the general witness-sending branch for arbitrary accepted
   children, including inconsistent traces. Never infer consistency
   from a signature or silently ignore a mismatched continuation.
3. Prove lane pairing and zero masks, basis recurrence versus novelAt,
   signed message offsets, selector expansion, fixed pivot equations,
   projection and reconstruction, bit unpacking and the new stack
   transpose. Derive a static elimination plan or a uniform bound
   over public coefficients, including zeros and repeated positions.
   Cache invariant selectors and update both products with identical
   dynamic coefficients. Rebuilding the full matrix in Python is
   unsuitable for online verification.
4. Put the additional nine queries inside the existing qV limit
   (16,384). A 1,021-query terminal fixture would use 1,030 if all
   other counts held. Prove the bound on every branch and align SIGN,
   replay, log offsets and extraction. Replace the succinct decoder
   while retaining the general branch. The published machine already
   uses 1,044,591 of 1,048,576 statements.

[Fuel.lean](Fuel.lean) reproduces the master's unified decoder limit
of 242,148,429,141,830 + 2,548t and 125,742 statements. Changing the
descent to six high rounds and 4+3 low rounds at 22/20 gives
119,662,428,230,480 + 2,548t and 127,726 statements in the proxy.
At 22/18 the corresponding fixed cost is 105,226,322,052,524 and
size 126,464. The proxy charges the old front, expansion and output.
It cannot be executed as the new decoder. Recompute buffer disjointness,
challenge copies, message sizes and output projection, then certify
the entire machine against the claim of 2^48 + 8,192t. In particular
the terminal extraction and reconstruction costs are separate.

## Reproduction

Use the repository Nix shell and a built Lean certificate stage matching
[packing.md](../../packing.md), with the 1600 split from
[package.py](../internal/package.py). The development modules are
outside the evaluated lean directory. The checked-in lean directory
alone is insufficient. Here tree is the staged submission build root
and cert is the organiser Lake project with its dependencies.

```sh
nix develop --command bash --noprofile --norc
# Set tree and cert to the built roots described above.
export LEAN_PATH=$(echo "$tree"/.lake/build/lib/lean "$cert"/.lake/build/lib/lean "$cert"/.lake/packages/*/.lake/build/lib/lean | tr ' ' ':')
mkdir -p .lake
bash submissions/final/rs-guess/positions/run.sh "$PWD/.lake/positions"
```

Choose a fresh output directory with 1 GiB free and an x86-64 CPU
with PCLMUL. The script runs the Lean checks, generates all eight
matrices, applies the three reductions, checks both additional passes
and emits results.csv. Timings are local and vary with the host.

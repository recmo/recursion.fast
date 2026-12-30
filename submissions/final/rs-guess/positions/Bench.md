See [the follow-up](Fold.md) for the eight-lane 3/4/4 schedule at unchanged full-length rate.

# Native 7/6 and terminal opening tests

The [sample data](timings.csv) records the artifact hashes, query counts, bytes and timings.

These are two independent tests. **There is no signed end-to-end score.**
The evaluated submission, general fallback and its resource declarations
are unchanged. Neither experimental verifier has been added to dispatch.

## Intermediate

[intermediate.py](intermediate.py) stages the repository's joint prover
for the original or revised schedule. Both runs use the same previously
saved step-15 checkpoint, public key, setup, statements, step-16 leaf and
local test oracle (32 bytes of 0x07). Checkpoint parsing authenticates
the children. Witness generation checks both Q circuits and their
projections. Each run includes tree, sponge and typed reductions, keyed
commitments, grinding and both WHIR openings. The driver validates every
trace length and recomputes every oracle response after the timer.
Repeated runs reuse the same grinding outcomes. They measure runtime
variation on this input, not expected grinding over fresh keys.

| Schedule | Median prove (s) | Lean replay A / B (s) | Proof bytes | Trace bytes | Queries |
|---|---:|---:|---:|---:|---:|
| Master 8/5 | 5.229 | 5.380 / 6.056 | 166408 | 278999 | 1585 |
| Trial 7/6 | 4.348 | 5.162 / 6.113 | 161872 | 277143 | 1624 |

Each intermediate proof and trace was byte-identical across its three runs.
The standalone compiled Lean reader timings are single samples per statement
after startup checks. These are separate from the final badge budget.

The two 7/6 variants have the same intermediate. The reveal changes
the outer computation. [Replay.lean](Replay.lean) implements the 7/6
arithmetic and exact transcript walk. [TestReplay.lean](TestReplay.lean)
reassembles from the trace, checks both statement requests and rejects
mutations of the statement, key, version, cap, last byte and trace.
The public check packs both actual first draws in 59 bytes, checks all
11 answers against the trace, compares the nine continuation inputs
and follows all 51 positions through the four-way queries to the cap.
[actual.sh](actual.sh) rebuilds the public matrix on that reveal.
The local test oracle does not issue service signatures. Signed replay
under a fresh key would require generating the preceding stream with
that same service.

## RRS opening

[terminal.py](terminal.py) stages a full-domain commitment, opening,
compact encoding, decoding and dense reader round trip. It also checks
six one-byte mutations, truncation and an incorrect target. Inputs are
deterministic random subfield values and dense weights, with 169 pages
for the baseline, 156 for the private control and 144 for both public
cases. The two public cases use identical unplaced values and weights
for each seed. The packed layout uses a column-major bijection and
zeroes the unused rows. It is not a projection of an actual signed
intermediate witness.

* The 14, 13 and 12 column tests use master's 24,832/1,552/97 low
  lengths, 15/12/9 openings, 1600/295 bit grades and 26-window selector.
  The shortened L0 payloads have 224, 208 and 192 bytes respectively.
* The nine-column test uses 32,768/2,048/128 low lengths and 144-byte
  L0 rows. The comparison uses the full-length fast11 reference
  profile (17/11/9, earlier domains, whole-byte grades and first
  eligible nonces). Its low-degree and path costs differ. Applying
  master's shortened ticket thresholds at full degree would require
  a new justification. No such assumption is made here.

These opening bytes exclude the recursive front, position reveal,
final recovery tag substitution and front packing. The dense replay
timings use the native Rust reader and include capture, not the Lean
badge. The 64 ms verifier cap applies to the complete signed verifier.
A product of these stage times and opening sizes is not a benchmark score.

## Reproduction

Use the [certificate setup](README.md#reproduction), the staged native
master directory containing pin/src/crates and src/terminal from the
1600/295 release, and an existing stream directory with setup, vk.hex,
statements, proof-15.bin and leaf-16.bin. From the repository root in
the Nix shell, set MASTER_NATIVE and STREAM to absolute paths and run

```sh
bash submissions/final/rs-guess/positions/bench.sh "$PWD/.lake/whir-bench"
```

All generated Rust and Lean files go to a fresh scratch directory.
The driver uses eight workers, builds with target-cpu=native, and
runs the heavy stages sequentially. The staging script works around
a borrow conflict in the pinned GFNI scratch code by copying the
accumulator to a temporary and writing it back in both builds.

For the faster standalone replay set LEAN_STAGE to the corresponding
certificate work/tree directory with built badge objects and the
original link response file. [reader.sh](reader.sh) compiles a separate
test executable with the staged definitions. Only test-generated C has
its Lean package prefix adjusted. The entry points and initializer
names used by the test are set at compile and link time. No badge or
harness files are rewritten. The interpreted path is much slower.

## Security scope

The initial 372,550 agreement parameter passes the individual round
checks but gives a first list bound of 1,076. With 128 stacked claims,
1,076 × 131 exceeds the 121,280 allowance at 17 batch grinding bits.
The revised analysis uses 373,500, giving a list bound of 702, which
fits master's existing allowance of 708. The agreement parameter is
used for analysis and decoding. The verifier's position draws, row
widths, number of openings and nonce tests are unchanged.

The runtime trial reuses the child tag with a different parameter
version. Native replay here concerns the unsigned intermediate
verifier. The public bytes and dynamic matrix still need binding
into the outer transcript, a native signed-witness projection and
a proof of the composed verifier and extractor. The original fallback
is untouched. No new claim of completeness or 128-bit knowledge
soundness for the composed variants follows from the test.

## Opening results

The samples below use seeds 739391, 739392 and 739393, in that order.
The timings are medians on a shared host. All twelve positive replays
and 96 negative tests passed.

| Columns | Compact bytes by seed | Median bytes | Prove (s) | Read (ms) |
|---|---|---:|---:|---:|
| 14 shortened | 31846, 32249, 32072 | 32072 | 18.235 | 10.579 |
| 13 shortened | 32453, 31966, 31864 | 31966 | 18.562 | 9.348 |
| 12 shortened | 32032, 31472, 32148 | 32032 | 16.557 | 9.339 |
| 9 full | 33373, 33468, 32883 | 33373 | 14.224 | 17.328 |

The non-path part of each compact opening is exactly 13,168, 12,928,
12,688 and 12,496 bytes respectively. Nine full columns save just
192 fixed bytes versus twelve shortened columns under these profiles.
The path increase more than consumes that saving on all three seeds.
At the measured medians the 12-column case plus 59 reveal bytes is
19 bytes larger than the 14-column opening alone. This is a small
sample of independent path draws, not a population estimate.

## Real position draws and proof checks

The 59-byte reveal from the native trial gave the same layout as the
synthetic case. Release compression kept 188,733 of 242,731 cells.
Including the private allowance gives 190,779 typed words and 155 pages.
Two additional linear elimination passes and denser bit storage gave
154,601 typed words, 1,758,437 terms and 588,777 aligned K words.
The 144-page layout has 1,047 spare words. All four selectors agreed
after reconstruction on three random vectors at each pass. These are
matrix checks. A satisfying signed witness still needs to be projected.

[proofs.sh](proofs.sh) generates and checks the 7/6 candidate, opening,
batch and refinement modules from master. The generated Trial.Ladder.twin
relates the private program to the fast replay given the leaf and sponge
static checks. It does not prove that the public matrix implements that
program. A second compiled replay after factoring out the commitment
passed both statements again, taking 4.927 / 4.560 s for master and
4.395 / 4.611 s for 7/6.

## Removing one binary fold at fixed nominal rate

Halving both L0 low length and L0 evaluation domain would let the
first reduction take three binary folds instead of four while retaining
the current L1 low length. Each page contains 2,048 paired coefficients.
[Checks.lean](Checks.lean) checks the integer capacities for the
294,912 coefficients of the 144-page layout.

| Starting profile | Half L0 length | Half L0 domain | Columns needed | Maximum pages with 16 lanes | Shortfall |
|---|---:|---:|---:|---:|---:|
| Master shortened | 12,416 | 7,602,176 | 24 | 97 | 47 pages |
| Full reference | 16,384 | 4,194,304 | 18 | 128 | 16 pages |

Using every lane requires moving the packed nonces out of the L0
zero suffix. With one lane reserved, the ceilings are 90.9375 and
120 pages. With unchanged active column counts the 12 shortened and
nine full cases fit just 72.75 and 72 pages. The 16-lane gaps measured
against actual aligned occupancy are 191,465 and 64,489 K words.
Even dropping all state stride padding would save just 10,800 words.
At master's rate, the padded states already consume 384,000 of
397,312 words, leaving less than the trace alone. The 128-page target
uses a different rate from master. These are necessary capacities.
Changing the schedule also requires checking guard degrees, domains,
query tickets, wire packing and soundness again.

For the intermediate WHIR stack itself, a 7/6 to 6/6 reduction at
unchanged 32,768 low length would leave 64 lanes. The current 49 node
and 48 tree lanes exceed this by 33. Public specialization is applied
later and leaves those intermediate inputs unchanged.

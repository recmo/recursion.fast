# Five-checkpoint sponge and full-length 3/4/4 opening

This is a **partial protocol benchmark** on master f4fda1ac51f9e2b67237a468895f8d51bbf236a4.
The two standalone Rust programs reduce Keccak, batch the resulting
claims and open the committed stack in one Fiat–Shamir transcript.
They have independent readers. They do not prove the full recursive
relation. Nothing in submission dispatch, fallback, assembly, declared
error or verifier has changed.

## Paired results

The five-checkpoint trial was **larger in all six pairs**. The median
paired increase was 1,427.5 bytes. The paired path increase was
1,540.5 bytes at the median, outweighing the 113 fixed bytes saved.
These are real serialized byte counts for the tested components.
Whether the full signed proof shrinks remains unmeasured.

| Median over six runs | Six checkpoints | Five checkpoints |
|---|---:|---:|
| Serialized bytes | 35,837 | 37,235.5 |
| Prove (s) | 15.937 | 13.057 |
| Sponge GKR alone (s) | 0.892 | 1.156 |
| Dense reader (ms) | 123.33 | 55.44 |
| Reader queries | 1,012 | 1,060 |

[Sample measurements](paired.csv) include byte splits and SHA-256
digests. For seeds 739391 through 739396 the increases were 1,397,
1,157, 1,557, 1,215, 1,458 and 1,470 bytes. The median of differences
uses the matched pairs. All 12 trials passed direct endpoint checks,
seven mutation tests each, and a fresh reader process that accepted
the saved artifact and rejected truncation and an appended byte.
The control ran first in every pair on a shared host. Timing includes
nonce variation and is less reliable than the size accounting.

## Experiment

* The six-checkpoint control consumes the saved master 8/5 intermediate
  trace. It uses the 14-column shortened opening, 4/4/4 folds, 15/12/9
  draws and the release window selector. It uses the standalone sponge
  sumchecks so both sides cover the same computation.
* The five-checkpoint trial consumes the 7/6 intermediate trace from the
  [intermediate benchmark](Bench.md). It has a 59-byte reveal bound in
  the transcript header. The 3/4/4 opening uses 32,768/2,048/128 low
  lengths, the full-length reference domains, 17/11/9 draws, byte grades
  and first eligible nonces. The 128-byte L0 row contains eight active
  elements. Only the CRT workspace is padded to 16. A separate nonce
  table replaces suffix storage. These are simultaneous changes, so the
  paired difference cannot be attributed just to the number of folds.
* Both programs commit before the sponge draws. The trial stores five
  checkpoints at rounds 5, 10, 15, 20 and 24. After three layers, the
  shorter segment is already at its input. The prover sends that
  contribution before the next sumcheck challenge. The fourth layer
  covers the other four segments with zeroes in the unused positions.
  The verifier batches the extra endpoint with squared mixing weight.
  It reconstructs the omitted first scalar from the local gate equation,
  rejecting a zero coefficient. All three endpoint claims are also checked
  against direct evaluation of the uncompressed states in the test.
* The trial uses a 2,496-row stride and stores the entire tagged trace.
  The five sets of states occupy 77 pages, inputs two and stream with
  signature allowance nine. Reserving one bit page and 38 typed pages
  gives 127. The latter regions are unpopulated in this experiment.
  This differs from the earlier stride-2,560 [alias layout](Fold.md).
* Both use the same local test oracle, eight workers, and one saved child
  trace per schedule. Each pair uses a distinct seed for the 450 synthetic
  permutation inputs in place of authentication and statement blocks.
  The timings include commitment, reduction, opening and packing. They
  exclude constructing the state fixture and direct diagnostic checks.
  The dense reference reader is Rust. Its time is unrelated to the
  official Lean badge timing. The reader query count excludes public
  position expansion and the missing recursive operations.

## Byte accounting

| Fixed component | Six checkpoints | Five checkpoints | Change |
|---|---:|---:|---:|
| Packed sponge and batching | 3,549 | 4,563 | +1,014 |
| Position reveal | 0 | 59 | +59 |
| Opening except paths | 13,168 | 11,982 | −1,186 |
| Total except paths | 16,717 | 16,604 | −113 |

The raw sponge grows from 4,000 to 5,192 bytes. It adds 25 nonce
slots, 61 ordinary field elements and the split field. The independent
opening-only runs on seeds 739391 through 739393 produced 32,396,
32,550 and 32,427 compact bytes for 3/4/4. The corresponding master
opening measurements are in [timings.csv](timings.csv). These runs
use synthetic dense weights. They are separate from the paired trials.

## Scope of verification

[Five.lean](Five.lean) checks a shorter valid probe path and its seed
mass bound at the full-length degree envelope, probe injectivity, the
first query inequality conditional on the reference agreement, and
the algebraic cancellation of the short segment. These checks do not
establish 128-bit knowledge soundness or completeness of a composed
variant. The generic fallback still belongs to the unchanged entry.

The saved intermediate traces are unsigned. The specialized matrix
has no projected satisfying signed witness here. The trial omits the
typed and accumulator reductions, signature authentication, public
chain-to-cell constraints, recursive statement header, final recovery
tag and service replay. The 7/6 reveal was checked against its real trace
in the separate intermediate test. The standalone reader binds its
bytes but does not check the WHIR relation. Extending the measured
comparison to a submission needs those checks, a changed shared
sumcheck, updated wire and extractor, and a Lean certificate covering
the new degrees, budgets, qV, fuel and fallback. The timing and size
results cannot be used as a submission score.

## Reproduction

In the repository Nix shell set MASTER_NATIVE to the absolute staged
release and JOINT_DIR to the [benchmark output](Bench.md#reproduction)
containing master/joint.trace, 76/joint.trace and 76/reveal. Use a new
scratch directory. With the packed Lean environment on LEAN_PATH run

```sh
p=submissions/final/rs-guess/positions
bash "$p/paired.sh" "$PWD/.lake/paired-five"
lean -j1 -s524288 "$p/Five.lean"
```

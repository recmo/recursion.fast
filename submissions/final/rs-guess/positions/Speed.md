# Accelerated verification of the recovered schedules

The accelerated AVX2 reader accepted both [saved signed proofs](Recovered.md). It changed neither proof bytes nor the sequence of oracle queries. These are local Rust reader times on the same saved files, with no new prover or keyless service run.

| Draws | Proof bytes | Calls | Dense median | Accelerated median | Decrease |
|---|---:|---:|---:|---:|---:|
| 14/11/9 | 33,763 | 982 | 290.559 ms | 263.996 ms | 9.14% |
| 15/11/9 | 34,016 | 985 | 290.267 ms | 268.847 ms | 7.38% |

[bench_speed.py](bench_speed.py) runs each executable eight times in a fresh process, alternating the order within each pair. The figures use the reader's internal timer. The staged master reader took 304.218 ms in a separate three-run median. Only the compiled Lean badge can establish compliance with the 64 ms verifier cap. The verifier is unscored, so these changes establish no new product score.

## Implementation

[The staging script](speed_stage.py) changes the two recovered readers. The native ports adapt master's private 14-column algorithms to dynamic coefficients and 12 shortened columns.

- [SpeedMatrix and SparsePhi](speed.rs) split the matrix point into 10/10/10/11 bits. The reader groups terms by high coordinates and selector after installing the public coefficients. Both sparse circuits share equality tables and common prefix and suffix terms.
- [SpeedLanes4 and LoweredProjection](lowered.rs) group ten tiles per regular lane into 4 + 4 + 2. The reader projects the initial weight against the final 97 entries using the twelve challenges and four Frobenius twists. Clamped rows, aliases, stream copies and bit planes retain their original contributions. Switch and probe terms still fold separately. The prover keeps the dense self-check.

Both schedules passed seven terminal tests each. With `CHECK_SPEED=1` the reader compares the matrix value, both Phi evaluations and the complete projected value to dense calculations. Signed replay consumed every trace entry. The independent audit checked all 21 thresholds and eleven child digests per proof. Both readers rejected proof, disclosure and statement mutations and the other schedule's proof.

## Lean replay and scope

[speed_replay.py](speed_replay.py) recompiles the four master Lean sources and local checks against the staged package. It orders affected modules by their imports and calls [RadiusReplay](../RadiusReplay.lean) with shared imports. The kernel replay of 261 modules through the private dispatch and Solution took 182.534 s, excluding compilation and import loading. [SpeedChecks](SpeedChecks.lean) separately passed replay in 187 ms and joins the same batch on subsequent builds. It proves regular lane addressing, the 12-column permutation and the grouped triple identity.

The private certificate remains specific to its original layout. The local replay does not certify the Rust ports, replay the full generated radius proof, or prove the assembled public-position verifier equivalent. The [14/11/9 certificate](Proof76.md) now includes the combined knowledge, completeness, query and fuel proofs and the general fallback. This does not cover 15/11/9. Production and the harness are unchanged.

## Reproduction

Use the [signed comparison setup](Signed.md) and include the staged certificate tree's `.lake/build/lib/lean` in `LEAN_PATH`. The tree must contain the submission sources alongside the build. From the repository root in the Nix shell run

```sh
DRAWS=recovered bash submissions/final/rs-guess/positions/signed.sh "$PWD/.lake/recovered-speed"
```

This builds both dense and accelerated binaries, runs the signed comparison and writes `kernel.log` and `timings.log`. To repeat only verification from that output directory with the same environment, run

```sh
export LEAN_PATH="$PWD/kernel:$PWD:$LEAN_PATH"
src="$(git rev-parse --show-toplevel)/submissions/final/rs-guess/positions"
bash "$src/verify_signed.sh"
python3 -B "$src/bench_speed.py"
```

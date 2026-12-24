# Packed BEEP with 41 openings

This final-proof-size entry builds on [#946](https://github.com/Layr-Labs/recursion.fast/pull/946). It keeps the recursive stack and graded Merkle trees from #674 and the packed BEEP argument and machine extractor derived from #901. The eight-way CRT encoder and the first two numerical grids come from [GumbiiDigital’s Fast-BEEP #939](https://github.com/Layr-Labs/recursion.fast/pull/939) at ee6f9fb432ffb9dd78f7409878a7a644753ef1e5. [Dependency metadata](yukon-dependencies.json) records the four sources.

| Layer | Dimension | Old domain → new domain | Openings | Nonce budget |
| --- | ---: | ---: | ---: | ---: |
| First | 32,768 | 5,242,880 → 8,388,608 | 21 → 18 | 16,000,000 |
| Middle | 2,048 | 3,145,728 → 4,194,304 | 14 → 13 | 5,000,000 |
| Last | 128 | 2,359,296 → 2,359,296 | 10 → 10 | 6,000,000 |

Each layer still folds four times. The larger domains lower the first two code rates enough to remove four 256-byte rows. Fixed proof bytes fall from 22,776 to 21,752. Merkle paths vary with the transcript. The prover searches deterministically for short multiproofs and continues to the first admissible nonce if the budget yields none. It hashes batches of up to 2²¹ rows and regenerates selected rows for opening and folding. This trades more leaf hashing for smaller proofs and bounds scratch space.

The Lean proofs adjust agreement bounds, draw thresholds, authentication lengths, tape offsets and extractor costs. The declared error remains 2⁻¹²⁸, completeness error zero, verifier query limit 16,384 and fuel 2⁴⁸ + 8,192t. [Parameters.lean](Parameters.lean) checks the numerical choices. The [size model](estimate.py) uses 5,000 trials with a Poisson approximation for admissible nonce counts. It estimates a median of 43,520 bytes and a 95th percentile of 43,892 bytes. The target of 44,000 bytes is probabilistic.

## Reproduction

Start at the repository root with `nix develop --command bash --noprofile --norc`. Set `PACKED674_INPUTS` to a directory with both archives listed in [inputs.sha256](inputs.sha256), or use `BASE_REPO` for the Git repository containing #674 and keep the #901 source commit available locally. With split static glibc, set `GLIBC_STATIC_LIB` to the directory containing its `libc.a`.

```bash
p=submissions/final/packed674
lean "$p/Parameters.lean"
python3 "$p/estimate.py"
bash "$p/release.sh"
```

The last command prints the path and SHA-256 of a deterministic archive. Extract it into a prepared organiser checkout with an empty submissions/final directory. Run `rf-cert final` there. To exercise the linked binary on a local machine with extended timeouts, use a fresh output directory and set `PROVER` and `ORACLE` to the absolute paths of the linked prover and rf-oracle.

```bash
python3 "$p/integrated/replay.py" "$PROVER" "$ORACLE" .lake/packed41-stream \
  --timeout 1200 --request-lock /tmp/rf674-native.lock
```

## Local validation

Archive SHA-256 `c61f5fa1fc43283f4bf951d418c5f12e69ce1aad6746345e7066d14284b1c755` passed the full local certificate check. The cold build took 1,177.5 s of 1,200 s, comparator 436.9 s, gate 71.9 s and badge build 93.9 s. The cold build has little margin. The local certificate establishes the Lean result independently of the benchmark time limits.

Yukon rejected #946 because its official verifier median was 86.269 ms against the 64 ms cap, despite a 60.634 ms local median. A local pass alone cannot establish official performance.

The integrated 16-step test used seed 674 and a fresh oracle. Its **43,301-byte** final proof comprised 21,752 fixed bytes plus 9,572, 6,874 and 5,103 sibling bytes. That is 1,925 bytes below the previous local sample of 45,226. The signed file was 188,157 bytes with 1,161 queries. Secure replay reproduced all 16 files byte for byte and replayed all 31 signatures with zero refusals or mismatches.

On the i5-14500 the portable timed stream took 3,891.626 s and the secure stream took 3,149.724 s. The last requests took 224.351 s and 227.724 s respectively, exceeding the season limits. This host could not exercise the Zen 4 AVX-512 path.

Three fresh, single-threaded compiled badge processes accepted the signed proof in 96.058, 59.890 and 58.927 ms after the organiser warm-up. The median was 59.890 ms. The previous local #946 proof with its own badge measured 63.928 ms in a separate three-process run on the same core. The spread precludes a reliable speedup estimate. A separate local sampling run over 240 checks attributed 48.6% of samples to frontClaim and 42.5% to projectWith, including 38.8% in frobDot7Fact. These are inclusive percentages. Projection and front arithmetic remain the main verifier optimization opportunities.

## Timing projections

[Recommended multipliers](ratios.csv) convert local i5-14500 measurements
to estimated Yukon times. Use the verifier median in milliseconds and all
other durations in seconds. A 64 ms verifier cap at 1.66× allows a local
median of 38.554 ms. The 59.890 ms measurement above projects to 99.417 ms.
See [the #1053 calibration](unified/Calibration1053.md) for the limits of whole-step timing projections.

```bash
python3 -B submissions/final/packed674/project.py --certificate "$RUN/certificate.json" \
    --replay "$LOG" --verifier-ms 96.058 59.890 58.927
```

For short terminal tests pass `--steps 3`. Only full streams get total
projections. Each request is checked against its own 20-second cap. These
estimates do not replace measurements on the official runner.

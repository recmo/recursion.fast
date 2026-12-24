# Accepted 17/11/9 release

[Yukon #1053](https://github.com/Layr-Labs/recursion.fast/pull/1053) scored
**1,149,289.91877083** on the final-proof-size track. The
[official benchmark](https://github.com/Layr-Labs/recursion.fast/actions/runs/51554388540)
reported ACCEPT, comparable and non-provisional. The timed prover took
28.492201 s for 16 steps. The 40,337-byte proof is 623 bytes below
40 KiB and 3,304 bytes smaller than the 43,641-byte joint baseline.
The signed file was 179,769 bytes. Only the final track passed. Intermediate
verification exceeds the every-track time limit.

The [diagnostic archive](https://nightly.link/Layr-Labs/recursion.fast/actions/runs/51554388540/benchmark-diagnostics-final.zip)
records all 16 timed and secure steps. The runner compared their outputs
byte for byte. It signed 31 traces and replayed all 31, with no mismatch
or refusal on either service. The step-14 signed file was 258,655 bytes.
Step 15 carried the 609,160-byte witness in a 613,952-byte signed file.
The final proof passed three fresh badge processes at 61.784075,
61.964633 and 62.017773 ms. Both final statement canaries were rejected.
The changed-opening check was local, using a separate shortened stream
and the development badge built from the same Lean files. The official
ZIP does not contain a copy of the signed proof or the badge executable.

## Official margins

| Component | Measured | Limit | Headroom |
| --- | ---: | ---: | ---: |
| Lean cold build | 758.7 s | 1,200 s | 441.3 s |
| Comparator and kernel replay | 583.8 s | 600 s | 16.2 s |
| Gate | 82.8 s | 120 s | 37.2 s |
| Badge build | 125.7 s | 180 s | 54.3 s |
| Setup | 17.587 s | 240 s | 222.413 s |
| Maximum request startup | 2.867 s | 10 s | 7.133 s |
| Maximum timed step 1–15 | 1.334 s | 20 s | 18.666 s |
| Maximum secure step 1–15 | 5.105 s | 20 s | 14.895 s |
| Timed step 16 | 10.190 s | 20 s | 9.810 s |
| Secure step 16 | 18.278 s | 20 s | 1.722 s |
| Verifier median | 61.965 ms | 64 ms | 2.035 ms |
| Entry clock | 925.760 s | 2,000 s | 1,074.240 s |
| Runner overhead | 47.448 s | 900 s | 852.552 s |

The secure requests totaled 85.890 s. The first 15 steps took 18.302 s
timed and 67.612 s secure. The clock includes additional work such as
startup and intermediate checks. The published record does not break
out every capped phase, including badge startup and native link time.

| Resource | Measured | Cap |
| --- | ---: | ---: |
| Upload bytes | 24,393,565 | 26,214,400 |
| Entry files | 491 | 2,048 |
| Entry bytes | 166,853,593 | 536,870,912 |
| Largest source file in bytes | 41,572,197 | 134,217,728 |
| Lean files | 483 | 1,024 |
| Lean bytes | 31,048,680 | 33,554,432 |
| Assembly files | 7 | 256 |
| Assembly bytes | 135,804,753 | 268,435,456 |
| Claim bytes | 160 | 65,536 |
| Peak prover bytes | 4,457,775,104 | 8,589,934,592 |
| Maximum work bytes | 5,087,232 | 4,294,967,296 |
| Largest proof bytes | 609,160 | 1,048,576 |
| Largest signed file bytes | 613,952 | 67,108,864 |

The clean certificate checks the declared per-query error 2⁻¹²⁸,
zero completeness error, 16,384 verifier queries and extractor fuel
2⁴⁸ + 8,192 t. The program and output caps are part of that certificate.
The protocol keeps [independent evaluation domains](sparse/SharedDomains.md).

## Local estimates and repeatability

The [shortened test](Release1048.md#pipelined-17119) measured 40,554 bytes
and a 37.519 ms signed median, leaving 7.236 ms under the local target.
At the agreed 1.43× ratio the projection was 53.652 ms, with 10.348 ms
projected margin. The official median exceeded the projection by 8.313 ms.
The first-eligible proof model gives 40,134.21 mean bytes. Both size and
search time vary with the oracle. The observed margins apply to this run.
The earlier whole-step native ratios severely understate the final step
and should not be used to predict another run.

## Reproduction and identity

Follow the [release instructions](README.md#release-staging-and-badge-checks)
at source commit `67d86e8` or later with the fast11 pipeline enabled.
The local gzip is 24,100,975 bytes. Yukon repacks it for upload.
The [archive audit](audit_yukon.py) reconstructed the same Git tree from
every file and checked both official records against it.

| Artifact | Identifier |
| --- | --- |
| Yukon submission | `e7be2f02-0edb-40c8-8dd1-b48920232de7` |
| Evaluated commit | `caad977dff7448c1f47666e4ec805e03b40a9a8f` |
| Submission Git tree | `e88fd73d7a85500763683a9f50cd4c3b9f346f39` |
| Archive SHA-256 | `fc5b7065c5dc6506fc29af958697d42ed4de98a6709146ab4796ef5f41896bd2` |
| Official prover SHA-256 | `d79938dc3645cefcd5cfe99a6710dd6e36b3714551df3ec74e6c3b4604be2ec0` |
| Official badge SHA-256 | `0cdb9f4caafacb7920650d4fbf7bf5808742226360497b5899a8b1bb43768608` |

# Yukon #1048 and the 17/11/9 follow-up

[Yukon #1048](https://github.com/Layr-Labs/recursion.fast/pull/1048)
was rejected on secure step 16. The [workflow](https://github.com/Layr-Labs/recursion.fast/actions/runs/51543006801)
finished successfully as a job. Its [evaluation files](https://nightly.link/Layr-Labs/recursion.fast/actions/runs/51543006801/benchmark-diagnostics-final.zip)
give the verdict and the following official measurements.

| Check | Seconds | Limit | Spare |
| --- | ---: | ---: | ---: |
| Lean | 756.7 | 1200 | 443.3 |
| Comparator | 563.7 | 600 | 36.3 |
| Gate | 83.0 | 120 | 37.0 |
| Badge build | 125.6 | 180 | 54.4 |
| Timed step 16 | 15.189 | 20 | 4.811 |
| Secure step 16 | timeout | 20 | none |

The timed stream finished in 33.457 s with 31 signatures. The last file
was 185,770 bytes with 41,733 proof bytes. The first 15 secure requests
took 68.654 s total and peaked at 5.308 s. The last diagnostic line
reports first-layer encoding at 3.330 s, leaves at 1.216 s and nodes at
0.450 s. No second-layer completion or opening search was reported.
The precise timeout location remains unknown. No official verifier timing
or score was obtained.

The shorter local 18/12/9 run matched four files and seven signatures,
with 41,888 proof bytes and a 36.959 ms signed badge median. The timed
and secure final requests took 20.843 and 25.764 s locally. The difference
between these and the official results makes the previous whole-step
calibration unsuitable for predicting the last request.

## First-eligible 17/11/9 before pipelining

At d671210 the [new covers](sparse/revive_l1/README.md) passed incremental
Solution and the development gate. The v4 release archive SHA-256 was
`6c6e31161e4c7be23095b9c809e5383526f63dae18dcd604ce9e5e0fef5f8bf8`.
The four-step local v3 test replayed all seven signatures, with no refusal
or mismatch. The proof had 39,962 bytes and 1,111 queries. Three fresh
signed checks took 40.685, 36.229 and 38.043 ms. The median projects to
54.401 ms at 1.43×. Both statement canaries and a modified opening failed.

The timed and secure final requests took 21.958 and 30.041 s on this
machine. Secure search and opening consumed 5.186 s, leaving 24.855 s
of other work. The middle-domain 17/12/9 fallback also passed incremental
Solution. Its projected search time is slightly higher and its mean proof
is about 747 bytes larger. Neither schedule addresses the early timeout
by itself. The unpipelined 17/11/9 package was held back.

## Pipelined 17/11/9

The [submission note](YUKON-fast11.md) describes the native changes.
The v3 development run used the existing checkpoint producer for the
first three requests and the revised linked executable for request four.
All four outputs and all seven signatures matched during secure replay.
The final file held 40,554 proof bytes and 1,130 queries. Three fresh
signed checks took 37.519, 37.690 and 37.000 ms. The median projects to
53.652 ms. Both statement canaries and a modified opening were rejected.

| Local final request | Before | Pipelined |
| --- | ---: | ---: |
| Timed | 21.958 s | 18.631 s |
| Timed excluding search and opening | 20.408 s | 16.612 s |
| Secure | 30.041 s | 25.057 s |
| Secure excluding search and opening | 24.855 s | 18.178 s |

The runs used different keys and leaves. The revised run searched about
108 million nonces against 79 million before. At #1048's measured service
rate, mean search would take 5.60 s. If only L0 improves from 5.93 to
3.33 s, the model gives about a 47% chance of finishing secure step 16.
If all three overlapped encoding phases scale by the old L0 encoding
ratio of 3.33/6.21, the model gives about 69%. Both scenarios assume
the other work remains constant and treat the service calibration as
sustained search throughput. Neither is an official pass probability.

The v4 archive has SHA-256
`fc5b7065c5dc6506fc29af958697d42ed4de98a6709146ab4796ef5f41896bd2`.
Its 483 Lean files match the earlier gated tree byte for byte. The
assembly linked with the submission compiler. The Yukon upload measured
24,393,565 bytes. To reconstruct this version use fast11, first-eligible
search, compact bundling, v4 and the default pipeline. To reconstruct
the earlier native build set `UNIFIED_PIPELINE=0`.

# Public 14/11/9 verifier profile

The fixtures come from the [matched AVX2 run](#three-terminal-avx2-stream) on master
`ddd6380` and the public-position candidate. Each verifier gets its own
signed final proof for the same statement. The prover, transcript,
Fiat–Shamir draws and opening positions are unchanged. The local CPU is
an Intel i5-14500. All timings below are local except where marked as
Yukon measurements or projections.

## Current result

**The window loop projects to 56.91–60.92 ms on Yukon.**
The slowest batch leaves 3.08 ms under the 64 ms cap. It would
take another 9.7% reduction to reach 55 ms at that calibration.
These estimates use the [historical 61.964633 ms run](../../packed674/unified/Release1053.md)
multiplied by the candidate median divided by the same-core median
of a local #1053 rebuild. That rebuild differs from the official badge.
A passing median estimate does not establish a reliable pass.

| CPU | Batch | #1053 ms | Master ms | Window loop ms | Projected Yukon ms |
|---|---|---:|---:|---:|---:|
| 4 | Row comparison | 36.973 | — | 34.007 | 56.99 |
| 4 | Master comparison | 37.830 | 49.583 | 34.744 | 56.91 |
| 19 | Row comparison | 56.167 | — | 55.117 | 60.81 |
| 19 | Master comparison | 56.394 | 76.268 | 55.447 | 60.92 |

Each batch used nine fresh processes per build and core with the
organizer warm-up and matching signed AVX2 fixtures. The first
rotated #1053, the window loop and a further change to row indexing.
The [second batch](calibrate76.py) compared #1053, the window loop
and master. All builds rejected the eight mutations on both cores.
The AVX2 prover binary still matches the producer of the 33,978-byte
proof with 989 oracle calls. The following window loop times include
all samples in milliseconds.

- CPU 4 row comparison — 35.288, 35.812, 34.007, 33.656, 33.798, 33.594, 34.375, 33.869, 35.553.
- CPU 4 master comparison — 35.496, 34.007, 34.091, 35.274, 34.708, 34.744, 34.439, 35.973, 36.033.
- CPU 19 row comparison — 55.126, 54.767, 55.214, 59.769, 54.842, 54.710, 55.083, 55.117, 59.532.
- CPU 19 master comparison — 54.636, 55.077, 59.165, 55.447, 57.900, 55.228, 55.023, 55.715, 55.571.

The first #1053 check on CPU 4 took 62.34 ms with 403 major page
faults. The median for that batch was 36.97 ms. On CPU 19, two of
the nine window checks and seven of the nine row trials took
59.5–60.3 ms. CPU time increased with wall time and none of those
checks reported major faults. The cause remains unresolved.

### Folding adjacent windows

[The window loop](Sponge76.lean) advances two machine-word indices
and appends each result directly to a preallocated array. The Gate
output uses two borrowed array reads and allocates one field element
per output. The original implementation remains available for arrays
of at least 2³⁰ elements. The [equivalence proof](Sponge76Message.lean)
covers every index, window size and stride. It connects the new loop
to the existing fold through `windowStep_eq` and `compactWindows_eq`.

Each warm comparison used 100 pairs in alternating ABBA order.
Positive paired savings favor the trial. The first two experiments
start from the shared parent rows. The last starts from the window loop.

| Change | CPU | Control ms | Trial ms | Median paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|---:|
| Prepared message dot products | 4 | 39.800 | 39.942 | −0.158 | 38/100 |
| Prepared message dot products | 19 | 56.047 | 56.466 | −0.294 | 32/100 |
| Window loop | 4 | 35.981 | 35.644 | 0.197 | 60/100 |
| Window loop | 19 | 55.409 | 55.128 | 0.259 | 67/100 |
| Machine-word row lookup and loop | 4 | 34.034 | 34.143 | −0.248 | 43/100 |
| Machine-word row lookup and loop | 19 | 55.520 | 55.412 | 0.175 | 56/100 |

Only the window loop was retained. Preparing both message streams
lost on both cores. The row lookup trial also lost on both cores in
fresh processes, with medians of 34.489 and 59.787 ms. The latter
projected to 65.96 ms.

### Lower digit weight reuse

Commit `565864b` derived 32 digit tables from one table using
Frobenius powers. The incremental Lean build and Gate passed.
In 100 warm ABBA pairs against the window loop, the trial took
2.29 ms longer on CPU 4 and 3.62 ms longer on CPU 19 by median
paired difference. It won 5 and 10 pairs respectively. The CPU 4
job was paused and resumed during the test. The release keeps
the window loop from `fe75a82`.

## Previous result with shared parent rows

**The two fresh batches per core project to 58.08–61.05 ms on Yukon.**
The smallest estimated margin is 2.95 ms under the 64 ms cap.
Reaching 55 ms requires another 9.9% reduction at the slowest estimate.
The [calibration](calibrate76.py) multiplies the historical
[61.964633 ms reference](../../packed674/unified/Release1053.md)
by the ratio of the candidate to a local rebuild of #1053 on the
same core. That rebuild differs from the official badge. These estimates
do not establish a reliable pass.

| CPU | Batch | #1053 ms | Master ms | Batched ms | Shared rows ms | Projected Yukon ms |
|---|---|---:|---:|---:|---:|---:|
| 4 | Initial | 36.730 | 49.308 | — | 34.425 | 58.08 |
| 4 | Repeat | 35.982 | — | 35.275 | 34.419 | 59.27 |
| 19 | Initial | 56.375 | 75.358 | — | 55.467 | 60.97 |
| 19 | Repeat | 56.344 | — | 56.207 | 55.516 | 61.05 |

Each batch used nine fresh processes per build and core, with the
organizer warm-up and signed AVX2 fixtures. The initial comparison
included master and eight negative tests for each build on each core.
All mutations were rejected. The repeat rotated the order of the
reference, the batched matrix control and the new version with both
row improvements. The shared rows saved 0.86 ms on CPU 4 and 0.69 ms
on CPU 19 in that repeat. One local CPU 19 check took 64.73 ms,
including 7.98 ms of runnable wait and 56.79 ms of CPU time. All
samples are included. The proof remains 33,978 bytes with 989 oracle
calls. Individual fresh checks took the following times in milliseconds.

- CPU 4 initial — 35.289, 34.121, 33.989, 34.285, 33.915, 34.935, 34.425, 35.331, 34.526.
- CPU 4 repeat — 37.159, 34.798, 34.419, 33.978, 36.216, 35.431, 33.996, 34.159, 34.266.
- CPU 19 initial — 55.390, 55.467, 55.418, 55.448, 55.574, 55.579, 54.985, 55.639, 64.733.
- CPU 19 repeat — 55.527, 55.374, 55.516, 55.364, 55.911, 55.441, 55.602, 55.497, 56.233.

### Starting both Horner recurrences from the first four weights

The [row calculation](../internal/SpeedRows.lean) used to multiply the
first four weights separately by each column's coefficients. For both
columns, the coefficient recurrence at indices 0, 2 and 3 adds one copy
of coefficient 63. For a shift by the field element x and weights
a, b, c and d, let u = (ax + b)x + c and v = ux + d. Start the remaining
60 steps at v and add v + u + a before multiplying by coefficient 63.
This removes eight base-field multiplications of extension-field
values per lane. Lean checks the three corrections and the unchanged
step at index 1 and proves the seeded recurrence for arbitrary inputs.

The [endpoint builder](Sponge76.lean) also reads the eight parent
lanes from weights 8 through 519 of each lower row before squaring it.
This removes the separate inverse Frobenius table for the 512 weights.
The proof identifies both row outputs with the original calculations.

Warm checks alternated each version with its immediate predecessor
in ABBA order. Positive paired savings favor the new version.

| Change | CPU | Control ms | Candidate ms | Median paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|---:|
| Horner initialization | 4 | 35.334 | 34.992 | 0.028 | 52/100 |
| Horner initialization | 19 | 56.478 | 56.101 | 0.437 | 75/100 |
| Shared parent rows | 4 | 35.632 | 35.549 | 0.198 | 55/100 |
| Shared parent rows | 19 | 55.978 | 55.865 | 0.168 | 61/100 |

The intermediate Horner build alone measured 34.616 and 55.489 ms
in nine fresh checks per core. The corresponding historical-reference
projections were 58.61 and 58.96 ms. CPU 19's reference fell from
58.314 to 56.375 ms between batches, accounting for most of the
difference in the two CPU 19 projections.

A separate CPU 19 stack sample over 200 checks per badge estimated
4.70 ms for endpoint construction before both changes and 4.06 ms
afterwards. Combined projection time fell from 28.54 to 27.30 ms.
These inclusive sample estimates overlap. The rotated fresh comparison
above measures the net change.

## Previous result with batched matrix updates

**The two fresh batches per core project to 59.37–62.11 ms on Yukon.**
The smallest estimated margin is 1.89 ms under the 64 ms cap.
Reaching 55 ms requires another 11.4% reduction at the slowest estimate.
The [calibration](calibrate76.py) multiplies the historical
[61.964633 ms reference](../../packed674/unified/Release1053.md)
by the ratio of the candidate to a local rebuild of #1053 on the
same core. That rebuild differs from the official badge. These estimates
do not establish a reliable pass.

| CPU | Batch | #1053 ms | Master ms | Previous ms | Batched ms | Projected Yukon ms |
|---|---|---:|---:|---:|---:|---:|
| 4 | Initial | 36.555 | 50.723 | — | 36.505 | 61.88 |
| 4 | Repeat | 35.359 | — | 35.892 | 35.440 | 62.11 |
| 19 | Initial | 58.496 | 75.347 | — | 56.051 | 59.37 |
| 19 | Repeat | 58.221 | — | 56.656 | 56.301 | 59.92 |

Each batch used nine fresh processes per build and core, with the
organizer warm-up and signed AVX2 fixtures. The initial comparison
included master and eight negative tests for each build on each core.
All mutations were rejected. The repeat rotated the order of the
reference, the previous selector-triple build and the batched build.
The previous build also projected to 60.30 ms on CPU 19 in that repeat,
down from its earlier 62.41 ms. Most of the apparent improvement
on that core comes from a slower reference. The candidate itself
saved 0.35 ms locally in the repeat. Its proof remains 33,978 bytes
with 989 oracle calls. Individual fresh checks took the following
times in milliseconds.

- CPU 4 initial — 34.383, 36.859, 35.349, 34.880, 36.505, 36.779, 34.505, 36.823, 38.101.
- CPU 4 repeat — 34.240, 37.107, 34.863, 35.440, 34.395, 35.643, 35.857, 34.852, 35.626.
- CPU 19 initial — 56.051, 56.262, 55.973, 55.665, 55.901, 56.435, 56.350, 55.708, 58.334.
- CPU 19 repeat — 56.367, 56.371, 56.333, 55.929, 55.813, 55.888, 56.387, 56.301, 56.198.

### Batching the paired matrix updates

The [setup plan](DynamicMatrix76.lean) groups adjacent pairs with
the same selector and both high coordinates. The [scan](DynamicMatrix76Fast.lean)
adds low weights before multiplying by a common coefficient and
keeps four unreduced words until the end of each run. On this template
the 15,475 paired updates need 11,210 scalar multiplications of
extension-field values and 784 final reductions. The 1,862 singles,
including variable offsets, retain their original evaluation order.
The new proof covers arbitrary coefficients and patch lists. Setup
stores only indices and static patch data.

Warm checks alternated the selector-triple control and the batched
version in ABBA order. Positive paired savings favor the new version.

| CPU | Control ms | Candidate ms | Median paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|
| 4 | 35.317 | 35.196 | 0.304 | 57/100 |
| 19 | 56.864 | 56.548 | 0.367 | 64/100 |

A separate CPU 19 stack sample over 200 checks per badge put
`changesFast` at 3.46 ms before batching and 2.90 ms afterwards,
including callees. The whole matrix evaluation moved from 10.14 to
9.55 ms. In the new build the combined projection took 28.54 ms
and the paired inner evaluator took 13.38 ms. These are inclusive
sample estimates. Use the paired wall times above for the net saving.

## Previous result with selector triples

**Fresh medians project to 60.80 and 62.41 ms on Yukon.**
The smaller estimated margin is 1.59 ms against the 64 ms cap.
Reaching 55 ms requires another 11.9% reduction at the slower estimate.
The [calibration](calibrate76.py) multiplies the historical
[61.964633 ms reference](../../packed674/unified/Release1053.md)
by the ratio of the candidate to a local rebuild of #1053 on the
same core. That rebuild differs from the official badge. These estimates
do not establish a reliable pass.

| CPU | #1053 ms | Master ms | 14/11/9 ms | Reduction vs master | Projected Yukon ms |
|---|---:|---:|---:|---:|---:|
| 4 | 35.754 | 48.412 | 35.084 | 27.5% | 60.80 |
| 19 | 56.193 | 75.492 | 56.598 | 25.0% | 62.41 |

Each build accepted its signed AVX2 fixture in nine fresh processes per
core after the organizer warm-up and rejected all eight mutations on
each core. The 14/11/9 proof remains 33,978 bytes with 989 oracle calls.
The fresh candidate checks took the following times in milliseconds.

- CPU 4 — 34.598, 36.004, 37.066, 36.646, 34.699, 34.605, 35.084, 35.672, 34.865.
- CPU 19 — 56.562, 56.087, 56.769, 56.644, 56.712, 56.440, 56.251, 56.598, 56.777.

### Sharing products across three selectors

The [setup pass](DynamicMatrix76.lean) extracts adjacent selectors
0, 1 and 2 only when both coordinates and the pattern index agree.
It finds 2,274 such triples in the fixed matrix. The general loop keeps
27,620 of the original 34,442 groups and 1,663 of the original 2,800
runs of equal X coordinates. The [evaluator](DynamicMatrix76Fast.lean)
sums the shared products and applies the factor `1 + g + g²` once.
The proof covers arbitrary group order. The setup plan contains only
static indices. The verifier still derives all field values from
the current proof and challenges.

Both experiments used the smaller page cache and shared parent
positions as the control. Each row covers 100 warm ABBA pairs.
Positive paired savings favor the trial.

| Trial | CPU | Control ms | Trial ms | Median paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|---:|
| Setup triples | 4 | 36.317 | 36.029 | 0.138 | 53 |
| Setup triples | 19 | 57.364 | 57.020 | 0.367 | 59 |
| Previous product | 4 | 35.215 | 35.109 | −0.031 | 48 |
| Previous product | 19 | 57.284 | 57.437 | −0.085 | 46 |

The release retains the setup pass. A separate trial reused the
previous product in 5,757 adjacent groups but required comparisons
inside the timed loop. It lost on both paired medians and was removed.
The local CPU 4 fresh median improved across batches while its
projection rose because the reference median fell faster. Use the
paired checks to assess small changes.

## Previous result with the smaller page cache and shared parent positions

**The two fresh batches project to 59.11 and 62.49 ms on Yukon.**
The smaller estimated margin is 1.51 ms against the 64 ms cap.
Reaching 55 ms requires another 12.0% reduction at the slower estimate.
The [calibration](calibrate76.py) uses the historical
[61.964633 ms reference](../../packed674/unified/Release1053.md)
times the ratio of the candidate to a local rebuild of #1053 on the
same core. That rebuild differs from the official badge. These estimates
do not establish a reliable pass.

| CPU | #1053 ms | Master ms | 14/11/9 ms | Reduction vs master | Projected Yukon ms |
|---|---:|---:|---:|---:|---:|
| 4 | 37.548 | 50.186 | 35.821 | 28.6% | 59.11 |
| 19 | 56.400 | 76.319 | 56.879 | 25.5% | 62.49 |

Each build accepted its signed AVX2 fixture in nine fresh processes per
core after the organizer warm-up and rejected all eight mutations on
each core. The 14/11/9 proof remains 33,978 bytes with 989 oracle calls.
The fresh candidate checks took the following times in milliseconds.

- CPU 4 — 35.821, 36.301, 35.017, 35.402, 37.924, 38.184, 36.581, 34.923, 35.099.
- CPU 19 — 56.834, 56.879, 56.891, 56.481, 56.421, 56.903, 57.021, 56.246, 56.929.

### Smaller high-page cache and shared parent positions

The [sponge](Sponge76.lean) builds 1,054 high-page entries per twist
instead of 2,304. State lanes have their own table. The
[lookup proof](Sponge76Route.lean) covers every index, including
direct evaluation below 1,250 and above 2,303. The verifier also
computes eight parent positions once per twist and shares them across
32 endpoint pairs. The [parent proof](Sponge76Message.lean) uses
the existing lane coefficient identity to combine the two weights.

Warm checks alternated the edge-factor control and this revision in
ABBA order. Positive paired savings favor the new version.

| CPU | Control ms | Candidate ms | Median paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|
| 4 | 36.537 | 35.748 | 0.466 | 62/100 |
| 19 | 57.740 | 57.216 | 0.393 | 86/100 |

## Previous result with shared edge factors

**The fresh medians project to 62.25 and 63.29 ms on Yukon.**
The smaller margin is 0.71 ms against the 64 ms cap. Reaching 55 ms
would require a further 13.1% reduction at the slower estimate. The
calibration uses the historical [61.964633 ms result](../../packed674/unified/Release1053.md)
times the ratio of the candidate to a local rebuild of #1053 on the
same core. These are projections. The local rebuild differs from the
official badge, and the margin is too narrow to claim a reliable pass.

| CPU | #1053 ms | Master ms | 14/11/9 ms | Reduction vs master | Projected Yukon ms |
|---|---:|---:|---:|---:|---:|
| 4 | 38.321 | 50.869 | 38.500 | 24.3% | 62.25 |
| 19 | 56.493 | 75.733 | 57.704 | 23.8% | 63.29 |

Each build accepted the matched AVX2 fixture in nine fresh processes
per core after the organizer warm-up and rejected all eight mutations
on each core. The 14/11/9 proof remains 33,978 bytes with 989 oracle
calls. The linked prover matched the original stream producer byte
for byte. The fresh candidate times in milliseconds were

- CPU 4 — 35.150, 39.327, 38.690, 36.660, 37.800, 38.500, 38.792, 38.293, 38.892.
- CPU 19 — 57.423, 57.231, 57.763, 57.622, 58.300, 57.403, 58.211, 57.704, 57.758.

### Reusing the edge factors across 17 lanes

The [edge calculation](Sponge76.lean) multiplies the five head
weights and three tail weights by their page and parity factors
once per row and twist. The unpaired digit at 182 always lands at an
even index. Its low-bit weight is therefore fixed and can be included
in the fourth tail tap. The [Lean proof](Sponge76Message.lean)
distributes the factors over the sums and checks that the extra tap
is within the destination table. This saves 42 full field products
per row and twist at the expense of 17 additional gather taps.

Both tests used the preceding verifier as the control, with 100 warm
pairs in ABBA order on each CPU. Positive paired savings favor the edit.

| Edit | CPU | Control ms | Trial ms | Median paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|---:|
| Edge factors | 4 | 37.058 | 37.111 | 0.032 | 51 |
| Edge factors | 19 | 58.556 | 58.190 | 0.344 | 73 |
| Digit splits | 4 | 36.295 | 36.303 | 0.362 | 57 |
| Digit splits | 19 | 58.242 | 58.256 | 0.034 | 52 |

The release retains the edge change for the CPU 19 saving. CPU 4 was
inconclusive. In a separate experiment the even offsets allowed the
eight digit splits to use 64 gather taps and eight scale products
in place of 128 taps. Preparing two shorter tables left no clear
overall benefit, so that experiment is excluded.

## Previous result with the shared state and previous-output lane

**Both fresh batches project below 64 ms, with as little as 0.11 ms
of headroom.** The range is 59.77–63.89 ms. This is too close to
call a reliable pass. The slowest estimate needs another 13.9%
reduction to reach 55 ms. Neither the official timing nor a full
clean comparator replay is confirmed.

| CPU | Batch | #1053 ms | Master ms | A ms | C ms | C projected Yukon ms |
|---|---|---:|---:|---:|---:|---:|
| 4 | Initial | 39.598 | 50.903 | — | 38.196 | 59.77 |
| 4 | Repeat | 42.752 | — | 40.348 | 41.385 | 59.98 |
| 4 | Pooled | 39.840 | — | — | 38.394 | 59.72 |
| 19 | Initial | 56.570 | 75.801 | — | 57.956 | 63.48 |
| 19 | Repeat | 60.492 | — | 61.023 | 62.376 | 63.89 |
| 19 | Pooled | 57.734 | — | — | 58.264 | 62.53 |

The [initial run](calibrate76.py) used nine fresh processes per build
and core with the organizer warm-up and the matched AVX2 fixtures.
A is the preceding build with shared row reads. C adds both changes
below. Against master, C reduced the local medians by 25.0% and 23.5%.
The candidate proof remains 33,978 bytes with 989 oracle calls.
All three builds rejected eight mutations per core. The first three
candidate startup times per core ranged from 8.11 to 9.21 s and
11.09 to 11.35 s.

The repeat ran #1053, A and C in rotating order, again with nine fresh
processes each. A was faster than C in the repeat on both cores. I kept
C based on the warm paired tests and the initial fresh timings. A
repeatable fresh-process improvement over A remains unproven. No
observations were discarded. Five of C's 36 individual local checks
exceeded 64 ms, all in the repeat. This count cannot estimate a Yukon
failure probability. The host recorded major page faults during some
checks, including 159 in the 61.76 ms CPU 4 check in the initial run.
The four CPU 19 checks above 64 ms did not have major faults.

Each projection uses the historical [61.964633 ms reference time](../../packed674/unified/Release1053.md)
times the ratio of C's median and the rebuilt #1053 median. The
rebuilt reference binary differs from the original. The pooled
rows use all 18 observations per core for each of those two builds.
Variation in the reference affects the ratios, especially on CPU 4.

Fresh C checks in ms, in run order

- CPU 4 initial — 38.760, 37.531, 38.196, 37.621, 61.763, 37.630, 36.950, 38.241, 38.547.
- CPU 4 repeat — 41.385, 37.952, 40.158, 43.505, 38.043, 66.142, 43.919, 41.554, 36.179.
- CPU 19 initial — 57.943, 58.106, 57.788, 58.194, 57.956, 58.335, 60.105, 57.855, 57.848.
- CPU 19 repeat — 58.026, 57.270, 64.263, 67.950, 62.376, 64.378, 66.708, 58.715, 60.314.

### Sharing the last five entries of a state lane

The [lower sponge row](Sponge76.lean) used 25 of the 30 available
coefficients per lane. Its other five entries are exactly the core
coefficients for the previous output and signature. For lane `l` and
pair `i`, the tile at `1250 + 10*l + 2*i + b` has the core index
`625 + 5*l + i`, with `b` selecting one of two common weights.
The [proof](Sponge76Message.lean) groups the ten terms into five
pairs and identifies their positions in the state table. They include
the zero at tile eight and the signature at tile nine. The first
25 state terms are unchanged.

Each lower row now prepares the five weighted pairs once and shares
them across all 25 lanes. One 30-term dot product replaces the
25-term state dot and the ten-term previous-output dot. The upper
row and the general fallback are unchanged. The CPU 4 profile put
2.33 ms per check in the general gather loop, down from 3.22 ms in
the immediately preceding build. That comparison excludes the extra
work in the state loop, which the full timings include.

The preceding change checks the bounds on both prepared arrays
once for all six components. It also uses the base-field product
when the twisted lane coefficient has zero imaginary part. The
[projection proof](Sponge76Projection.lean) uses equality to the
original field multiplication, including the other case.

The table reports 100 warm ABBA pairs per comparison. A uses the
shared row reads below. B adds the bounds and base-field changes.
C also uses the last five state coefficients.

| Change | CPU | Before ms | After ms | Median paired saving ms | Wins |
|---|---:|---:|---:|---:|---:|
| A to B | 4 | 38.886 | 39.040 | 0.142 | 57 |
| A to B | 19 | 59.529 | 59.341 | 0.184 | 58 |
| B to C | 4 | 38.859 | 38.389 | 0.433 | 71 |
| B to C | 19 | 59.156 | 58.444 | 0.718 | 86 |
| A to C | 4 | 38.591 | 37.684 | 0.458 | 79 |
| A to C | 19 | 59.176 | 58.417 | 0.867 | 85 |

## Previous result with shared row reads

**14/11/9 projects to 63.03 ms and 64.17 ms on Yukon.** The higher
estimate is 0.17 ms above the 64 ms verifier cap. Run-to-run variation
exceeds this difference. The 55 ms target requires another 12.7–14.3%
reduction. Neither the official timing nor a full clean comparator
replay is confirmed.

| CPU | #1053 ms | Master ms | Candidate ms | Projected Yukon ms |
|---|---:|---:|---:|---:|
| 4 | 38.625 | 51.208 | 39.292 | 63.03 |
| 19 | 57.102 | 76.232 | 59.130 | 64.17 |

[Calibration](calibrate76.py) used nine fresh processes per build and
core with the organizer warm-up and the matched AVX2 fixtures. The
projections multiply the historical [61.964633 ms reference time](../../packed674/unified/Release1053.md)
by the ratio of candidate and rebuilt reference medians. That reference
binary differs from the original Yukon binary. The local medians were
23.3% and 22.4% below master. The signed proof stays at 33,978 bytes
with 989 queries. Each build rejected all eight mutations on both cores.

Fresh candidate checks in ms, in run order

- CPU 4 — 39.194, 38.645, 38.939, 40.701, 40.394, 41.050, 39.577, 39.292, 39.246.
- CPU 19 — 59.130, 59.278, 58.394, 58.679, 59.925, 59.385, 60.161, 58.606, 58.418.

The three reported candidate startup times per core ranged from
8.00 to 8.25 s and 11.50 to 11.89 s. The remaining six checks per
core each recorded 63 minor faults and no system CPU time at 10 ms
resolution. The host recorded one compaction stall and one huge-page
fallback during the 60.161 ms check.

### Shared row reads

On CPU 19, a 200-check stack profile of the previous build attributed
5.04 ms per check to preparing the sponge endpoints, including 3.04 ms
in `fastRows`. The two Horner recurrences in [SpeedRows](../internal/SpeedRows.lean)
read the same 60 weights. They now use one pass with four scalar
accumulators. Generated C has one borrowed weight read per step.
The four initial coefficients and the scales lie in the base field,
so their products use the base-field multiplier. The Lean proof
relates the paired loop to the separate recurrences, including the
fallback for short and oversized arrays. The existing `lane_eq`
theorem still relates both outputs to the original 64-term sums.

| CPU | Previous ms | Combined ms | Median paired saving ms | Wins in 100 warm pairs |
|---|---:|---:|---:|---:|
| 4 | 39.517 | 39.334 | 0.178 | 56 |
| 19 | 59.780 | 59.489 | 0.343 | 75 |

The table uses alternating ABBA checks of the same proof in two warm
processes. The old CPU 4 profile attributed 0.82 ms to the two loops,
and the new one attributed 0.62 ms to the paired loop. These samples
include profiler overhead and are separate from the fresh runs.

## Previous result with the combined previous-output dot product

**14/11/9 projects to 62.78 ms and 65.08 ms on Yukon.** The higher
estimate is 1.08 ms over the cap. The 55 ms target requires another
12.4–15.5% reduction. These are projections using the historical
[Yukon reference time of 61.964633 ms](../../packed674/unified/Release1053.md)
times the ratio of candidate and reference medians. The rebuilt
reference differs from the original binary. Neither the official
timing nor a clean comparator replay is confirmed.

| CPU | #1053 ms | Master ms | Candidate ms | Projected Yukon ms |
|---|---:|---:|---:|---:|
| 4 | 39.010 | 51.020 | 39.524 | 62.78 |
| 19 | 56.449 | 77.784 | 59.287 | 65.08 |

The [matched run](calibrate76.py) used nine fresh processes per build
and core with the organizer warm-up and the signed AVX2 fixtures.
The candidate medians were 22.5% and 23.8% below master. The first
three startup times on each core were 8.57–9.08 s and 11.65–12.06 s.
The other six checks per core recorded 63 minor faults each and zero
host compaction stalls. The 33,978-byte candidate proof made 989
queries. Each build rejected all eight mutations on both cores.

Fresh candidate checks in ms, in run order

- CPU 4 — 39.792, 39.548, 39.544, 39.150, 38.347, 39.524, 39.536, 39.387, 39.413.
- CPU 19 — 59.385, 59.561, 59.287, 59.026, 59.372, 59.277, 59.340, 59.132, 59.248.

### One reduction for previous outputs and the signature

The [sponge evaluator](Sponge76.lean) now puts the seven complete
tiles, the partial eighth tile and the signature term into a single
ten-element dot product. The zero at index eight preserves the ten-tile
stride. This trades an extra zero product for two fewer field reductions
per lane. The [equivalence proof](Sponge76Carry.lean) expands the three
last entries and recovers the original sum for each of the 25 lanes.

A separate experiment computed the high X weights when a row finished
and shortened the three Y cache intervals. The 34,442 fixed groups
have 2,800 distinct X values. Computing them on demand avoided building
an 8,192-element table, but the paired test gave no consistent benefit.
I restored the previous matrix code. The table shows warm ABBA runs
with 100 pairs per core. Positive paired savings favor the trial.
A is the local setup build below, B adds the combined dot product,
and C adds the discarded matrix changes to B.

| Change | CPU | Before ms | After ms | Paired saving ms | Wins |
|---|---:|---:|---:|---:|---:|
| A to B | 4 | 40.202 | 40.127 | 0.098 | 53 |
| A to B | 19 | 59.744 | 59.401 | 0.327 | 67 |
| B to C | 4 | 39.779 | 39.730 | −0.077 | 46 |
| B to C | 19 | 59.882 | 59.923 | −0.043 | 47 |
| A to C | 4 | 39.631 | 39.627 | −0.029 | 49 |
| A to C | 19 | 60.133 | 59.861 | 0.181 | 66 |

## Previous result with local setup data

**14/11/9 projects to 62.62 ms on CPU 4 and 65.01 ms on CPU 19.**
The improvement comes primarily from how the generated badge manages
the setup data. The slower estimate remains 1.01 ms over the cap.
Reaching 55 ms would require another 12.2–15.4% reduction. Yukon
timing and a full clean comparator replay remain outstanding.

### Matched fresh checks with local setup data

| CPU | #1053 ms | Master ms | Candidate ms | Projected Yukon ms |
|---|---:|---:|---:|---:|
| 4 | 37.667 | 49.989 | 38.066 | 62.62 |
| 19 | 57.726 | 76.266 | 60.565 | 65.01 |

Each median uses nine fresh processes with the organizer warm-up.
The projection uses the same historical #1053 ratio described below.
The candidate was 23.9% and 20.6% faster than current master locally.
The CPU 19 estimate still needs a 1.6% reduction for 64 ms. Neither
calibration gives a comfortable margin. The CPU 4 reference included
an 83.75 ms outlier and the CPU 19 reference an 82.42 ms outlier.

Fresh candidate checks in ms, in run order

- CPU 4 — 36.558, 38.739, 39.299, 36.888, 39.109, 37.593, 38.938, 38.066, 36.942.
- CPU 19 — 61.125, 64.066, 63.798, 58.945, 62.450, 59.538, 60.565, 59.268, 60.456.

For the six instrumented candidate checks per core, minor faults were
49–63 and the host recorded no compaction stalls or huge-page fallbacks.
None of the 18 candidate checks exceeded 65 ms. The three logged
candidate startup times were 8.79–9.22 s on CPU 4 and 12.69–13.07 s
on CPU 19. One master startup took 16.48 s locally. The local
diagnostic does not enforce the official 16 s startup limit.

### Releasing setup data after validation

The [submission constructor](Solution76.lean.in) now takes the four
encoded strings as a single input. It decodes and validates the
plans and layout inside the call to `fromData`. The old generated
badge marked the whole decoded setup as persistent. Inspection of
the new Gate output confirmed that `staticSetup` is a function,
and that only the result of building the submission needs to survive
that call. The same template and checks feed `Public.entry` and the
same theorem proves the certificate.

In a three-process screen, CPU 4 checks took 36.75, 38.60 and 36.68 ms.
CPU 19 checks took 58.77, 59.41 and 63.64 ms. Minor faults dropped
from 1,429 to 63 per check. The host showed no compaction stalls or
huge-page fallbacks during those six checks. This is a change in
when memory is touched. Resident memory actually increased. In a
separate CPU 4 test, after the first accepted proof in each process,
the old build used 849 and 857 MiB RSS, the new one 1,180 and
1,174 MiB. Peak RSS also rose from 961 to 1,187–1,195 MiB.

In 100 warm ABBA pairs against B, the median paired saving was
0.119 ms on CPU 4 (53 wins) and −0.055 ms on CPU 19 (48 wins).
The reason to keep the change is its behavior in fresh processes.
### Direct tables and fresh-process memory use

The [matrix evaluator](DynamicMatrix76Fast.lean) builds each 13-bit
table from 128 low factors and 64 high factors. Each output entry
needs one product and writes directly into the final array. The
previous loop repeatedly appended the two halves of each intermediate
table. The theorem `chunk13_eq` proves equality of the weights and
radix for every point. It also covers the unchanged fallback for
other lengths.

The sampled time in the original expansion loop fell from 1.38 to
0.82 ms on CPU 4. The new loop itself took 0.38 ms. Each comparison
below used 100 warm pairs in ABBA order on the same core. Positive
paired savings favor the trial. A is the previous edge-pairing
build. B adds direct tables. C adds exact initial capacities for the
static decoder arrays to B. D starts from B and prepares the common
multiplier once per level of [window interpolation](Sponge76.lean).

| Change | CPU | Before ms | After ms | Paired saving ms | Wins |
|---|---:|---:|---:|---:|---:|
| A to B | 4 | 36.775 | 36.912 | −0.004 | 50 |
| A to B | 19 | 59.717 | 59.558 | 0.214 | 58 |
| B to C | 4 | 38.247 | 38.269 | 0.064 | 52 |
| B to C | 19 | 59.851 | 59.612 | 0.347 | 61 |
| B to D | 4 | 36.678 | 36.731 | 0.113 | 53 |
| B to D | 19 | 59.718 | 59.639 | −0.027 | 49 |

I discarded C after this fresh-process screen. Each observation
used a new badge with the organizer warm-up. The last two columns
are changes in host-wide counters during each check. They include
other host activity and cannot establish causation.

| Build | CPU | Three checks in ms | Minor faults per check | Compaction stalls | Huge-page fallbacks |
|---|---:|---|---:|---:|---:|
| B | 4 | 37.77, 38.78, 41.21 | 1429 | 12 | 4 |
| B | 19 | 61.17, 61.50, 61.30 | 1429 | 12 | 4 |
| C | 4 | 57.12, 43.94, 40.78 | 1447 | 15 | 5 |
| C | 19 | 151.22, 166.76, 62.01 | 1447–1514 | 15 | 5 |

The two slowest C checks recorded 90 and 110 ms of system CPU
time. The short screen cannot estimate a probability of missing the
cap. All timings used the default huge-page policy.

I also dropped D. Its warm timings were indistinguishable from B.

### Fresh checks with the direct tables

The [calibration driver](calibrate76.py) checked each matched AVX2
proof in nine fresh processes per core. The last column multiplies
B's median divided by the rebuilt reference median by the historical
[Yukon time of 61.964633 ms](../../packed674/unified/Release1053.md).
The rebuilt reference differs from the original binary. All
observations are included.

| CPU | #1053 ms | Master ms | B ms | B projected ms |
|---|---:|---:|---:|---:|
| 4 | 35.990 | 48.155 | 40.845 | 70.32 |
| 19 | 56.083 | 75.370 | 61.845 | 68.33 |

Fresh B checks in ms, in run order

- CPU 4 — 38.106, 40.069, 40.064, 143.142, 42.417, 111.478, 40.845, 121.208, 40.141.
- CPU 19 — 62.654, 61.487, 160.052, 63.019, 61.820, 61.722, 119.824, 61.845, 61.230.

The last six checks per build include scheduling and memory counters.
On CPU 4, B took 70–110 ms of system CPU time in its three longest
checks. B had 1,429 minor faults per check, master 133 and the
reference 128 on that core.

### Discarded sparse loop

I tested an unboxed loop for the diagonal terms in SparsePhi with
a Lean proof of equality to the original fold. Gate passed and the
generated loop allocated a result only on exit. Against the local
setup build, 100 alternating pairs on each core showed median
savings of 0.042 ms on CPU 4 (52 wins) and 0.029 ms on CPU 19
(51 wins). I restored the original fold and regenerated the Lean
package. It matched the benchmarked sources byte for byte.

## Previous result with edge pairing

**14/11/9 projects to 66.74 ms on CPU 4 and 68.82 ms using both
CPU 19 batches.** The initial CPU 19 batch alone projects to 124.68 ms.
The two aggregate estimates require another 4.1–7.0% reduction for
64 ms and 17.6–20.1% for 55 ms. There is no official candidate
timing or completed clean comparator replay.

### Sharing page windows and pairing input edges

The [sponge evaluator](Sponge76.lean) reads 17 input lanes at even
offsets. Each lane has a ten-word prefix, 432 aligned words and a
seven-word suffix. The prefix now uses five adjacent pairs. The
suffix uses three pairs and one separate word. All 17 offsets stay
within their destination pages for these two fragments. Empty source
points and out-of-range lane indices use the original reader.
[The proof](Sponge76Message.lean) checks the page bounds and factors
the first equality bit out of each pair. The unchanged page reader
still handles carries in the middle span.

The same 27 source weights provide all 48 aligned page sums. The
original reader used 432 gathered products. The new reader pads the
existing weights with zeros on both sides, then folds four equality
coordinates over windows of lengths 49, 45, 43 and 42. The final six
outputs beyond the 42 computed windows are zero. The lower layer
also now uses the same padding identity as the upper layer. These
changes affect evaluation only.

In an initial test, building the shared windows but recomputing the
weights cost 0.212 ms on CPU 4 and 0.130 ms on CPU 19. Reusing the
weights and simplifying padding reversed that result. For each row
below two warm processes checked the same proof in ABBA order for 100
pairs after an initial check. B adds the shared windows, weight reuse
and padding to the previous kernel A. C also pairs the edge words.

| Change | CPU | Before ms | After ms | Paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|---:|
| A to B | 4 | 37.027 | 37.012 | 0.355 | 56/100 |
| A to B | 19 | 60.065 | 59.813 | 0.247 | 62/100 |
| B to C | 4 | 37.516 | 37.126 | 0.455 | 59/100 |
| B to C | 19 | 60.030 | 59.881 | 0.153 | 55/100 |

A second test rotated startup order and reversed check order on every
other pass. Each process checked 50 proofs after its initial check.
The table reports median paired savings in ms. The combined change
won in all six rounds. Differences for either stage in isolation
varied in sign.

| CPU | Startup order | A to B | B to C | A to C |
|---|---|---:|---:|---:|
| 4 | CBA | −0.416 | 0.392 | 0.104 |
| 4 | BAC | 0.691 | 0.005 | 0.682 |
| 4 | ACB | 0.566 | −0.242 | 0.263 |
| 19 | CBA | −0.042 | 0.312 | 0.316 |
| 19 | BAC | 0.444 | 0.179 | 0.649 |
| 19 | ACB | 0.170 | −0.108 | 0.183 |

[The local comparison tool](paired_badges76.py) takes the badge loader,
the candidate's timed stream directory and the Gate-built binaries
in A, B, C order. Pin it to one core with taskset. Use
`--rotate --cycles 25` for the rotating test or supply two binaries
with the default settings for 100 pairs.

A final 100-pair comparison directly tested A against C with this
tool. On CPU 4 the medians were 37.700 and 37.292 ms, with a paired
saving of 0.613 ms and 63 wins. On CPU 19 they were 59.958 and
59.539 ms, with a paired saving of 0.458 ms and 78 wins.

### Fresh checks after edge pairing

The [calibration driver](calibrate76.py) ran the three signed final
proofs from the [matched AVX2 stream](#three-terminal-avx2-stream).
Each projected value is the ratio of the candidate and reference
medians multiplied by [61.964633 ms on Yukon](../../packed674/unified/Release1053.md).
The rebuilt reference badge differs from the original binary. All
observations are included. The pooled row uses both CPU 19 batches
for C and the reference. Only the initial batch included master.

| CPU and batch | Checks per build | #1053 ms | Master ms | A ms | C ms | C projected ms |
|---|---:|---:|---:|---:|---:|---:|
| 4 | 9 | 37.269 | 50.113 | — | 40.144 | 66.74 |
| 19 initial | 9 | 56.422 | 75.501 | — | 113.530 | 124.68 |
| 19 repeat | 9 | 57.737 | — | 62.296 | 63.062 | 67.68 |
| 19 pooled | 18 | 57.058 | — | — | 63.371 | 68.82 |

Candidate C first checks in ms, in run order

- CPU 4 — 41.455, 39.367, 90.910, 41.576, 41.447, 39.141, 37.975, 38.864, 40.144.
- CPU 19 initial — 63.183, 185.726, 62.204, 132.702, 61.898, 149.956, 62.161, 113.530, 114.080.
- CPU 19 repeat — 108.982, 61.442, 112.571, 62.201, 61.478, 63.558, 63.062, 139.845, 61.943.

Five of the first nine CPU 19 checks exceeded 110 ms. The four
instrumented slow checks recorded 60–90 ms of system CPU time each.
In the repeat, fresh processes for #1053, A and C alternated with
rotating order. All three saw at least one check above 100 ms. The
repeat does not establish a fresh-process speedup over A. The code
is retained for its consistent warm savings. Local system-time
variation remains unresolved and the full wall time counts.

All three incremental builds passed through `Solution` and Gate. The
latest package matched the compiled sources. The quick source check
found no violations. Each build in the initial fresh comparison
passed the eight negative checks on each CPU. The AVX2 prover matched
the previous stream producer byte for byte. The candidate still has
33,978 proof bytes and 989 oracle calls. No new prover run was needed
for the verifier-only changes.

## Previous result with the scalar lane gather

**14/11/9 projects to 64.44–66.48 ms on Yukon.** This is 0.44–2.48 ms
over the cap. A 55 ms target requires another 14.6–17.3% reduction.
The fresh local medians were 17.5–18.0% faster than master. No official
Yukon timing or successful clean comparator replay is available.

### Scalar reads for the nine-product lane gather

[The lane kernel](Sponge76.lean) splits even and odd bits twice and
accumulates nine masked integer products per component. It combines
the nine sums only after the final tap. The left input is shared over
25 lanes, and the right input over 32 rows. Each prepared factor stores
all six sets of nine scalar words in one allocation. The raw arrays
remain available to the fallback. The kernel proves equality to
`dotGFArr` for all input arrays, offsets and lengths. The [lane
proof](Sponge76Rows.lean) applies that equality to both layers.

The earlier separate-array trial also parsed a decimal bound in every
component and lane. Repeating the experiment with the immediate bound
and one wide record exposed a second issue. Gate materialized the
nine-word projections inside the loop, even though the standalone Lean
compiler had removed them. Passing nine scalar selectors let Gate
specialize the six loops without those allocations.

Each paired test compares the indicated version with the previous
matrix build on the same core, using 100 pairs in alternating ABBA
order after an initial check.

| Projection | CPU | Previous ms | Trial ms | Paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|---:|
| Temporary records, discarded | 4 | 37.842 | 49.937 | −12.405 | 1/100 |
| Temporary records, discarded | 19 | 60.288 | 80.335 | −20.104 | 2/100 |
| Direct scalar reads | 4 | 39.759 | 39.135 | 0.647 | 72/100 |
| Direct scalar reads | 19 | 60.250 | 60.276 | 0.035 | 53/100 |

The warm CPU 19 difference is inconclusive. The [fresh calibration](calibrate76.py)
uses nine first checks per build and CPU on the [matched AVX2
stream](#three-terminal-avx2-stream). It scales by the ratio of
[61.964633 ms on Yukon](../../packed674/unified/Release1053.md) to
the local #1053 median. The rebuilt reference differs from the original
binary. Changes in the reference and in outlier frequency affect the
projection, so the entire projected gain cannot be attributed to the
new loop.

| CPU | #1053 ms | Master ms | Candidate ms | Projected ms | Above cap ms |
|---|---:|---:|---:|---:|---:|
| 4 | 38.209 | 48.426 | 39.733 | 64.44 | 0.44 |
| 19 | 57.898 | 75.307 | 62.118 | 66.48 | 2.48 |

The candidate times in run order, including both checks above 100 ms, were

- CPU 4 — 39.516, 40.459, 104.861, 39.395, 38.659, 40.590, 39.928, 39.733, 38.518 ms.
- CPU 19 — 61.523, 62.205, 62.817, 62.161, 62.103, 61.823, 62.118, 119.299, 61.477 ms.

The incremental build through `Solution`, Gate and the quick source
check passed. Each build passed the eight rejection checks on both
cores. The linked AVX2 prover matches the replayed stream's producer.
The proof remains 33,978 bytes with 989 oracle calls.

## Previous result with the matrix buffer reservation

**14/11/9 projects to 67.59–69.74 ms on Yukon.** It needs a further
5.3–8.2% reduction to meet 64 ms and 18.6–21.1% to reach 55 ms.
Fresh local medians were 13.2–16.0% faster than master. The official
Yukon time and a successful full comparator run remain unverified.

### Removing decimal parsing and reserving the matrix buffer

A first-check sampling profile found `lean_cstr_to_nat` inside
[the pattern scanner](DynamicMatrix76Fast.lean). The generated C
parsed the decimal digits of 2³² every time it tested the pattern
length. Both the scan and grouped-row loop now use a 2³⁰ guard, which
Gate compiled to `lean_unsigned_to_nat(1073741824u)`. The original
array folds still handle all lengths above the fast-path limit. The
change affects dispatch only. The same Lean equalities cover both
branches.

The profile also caught an array expansion while building the tap
table. The second build reserves 24,448 entries for the two 8,192
entry tables and their 8,064 pairs. The generated badge allocates
that buffer before the first append. In three fresh CPU 4 checks per
build, minor faults fell from 1,508 to 1,460 each. The same four
transparent huge-page fallbacks occurred in both builds. The separate
fault diagnostic recorded 40.83, 87.69, 89.55 ms before and 39.24,
102.24, 40.60 ms after. It provides no evidence of a reliable change
in tail latency.

Each warm row compares 100 pairs in alternating ABBA order on the
same signed proof. The paired change is the median of the individual
differences. The buffer change is retained for its reduced allocation
cost. Its warm speed difference is too small to distinguish from noise.

| Change | CPU | Before ms | After ms | Paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|---:|
| Immediate length guard | 4 | 37.864 | 37.445 | 0.528 | 57/100 |
| Immediate length guard | 19 | 60.934 | 60.282 | 0.712 | 84/100 |
| Reserved buffer | 4 | 37.537 | 37.491 | 0.045 | 51/100 |
| Reserved buffer | 19 | 60.328 | 60.302 | 0.019 | 52/100 |

### Fresh checks after the matrix changes

Nine fresh processes per build and CPU checked the same [replayed
AVX2 stream](#three-terminal-avx2-stream). The [calibration
driver](calibrate76.py) divides each candidate median by the local
#1053 median and multiplies by [61.964633 ms on Yukon](../../packed674/unified/Release1053.md).
The rebuilt historical badge differs from the original.

| CPU | #1053 ms | Master ms | Candidate ms | Projected ms | Above cap ms |
|---|---:|---:|---:|---:|---:|
| 4 | 37.740 | 48.952 | 42.475 | 69.74 | 5.74 |
| 19 | 57.982 | 75.300 | 63.244 | 67.59 | 3.59 |

The candidate times in run order were

- CPU 4 — 103.284, 38.916, 39.823, 41.362, 99.208, 101.620, 41.306, 42.475, 91.265 ms.
- CPU 19 — 131.248, 63.434, 133.148, 62.338, 62.673, 62.417, 97.350, 63.244, 62.278 ms.

Seven of 18 checks exceeded 90 ms. All are included. The initial CPU
19 triplet had a median of 131.248 ms. Four of the twelve instrumented
CPU 4 and CPU 19 candidate checks combined recorded 40–60 ms of system
time. These are local observations on one proof. The change in the
calibrated estimate also reflects the varying reference medians.

Both incremental builds passed through `Solution` and Gate. The
packaged Lean sources matched the incremental build, the quick source
check found no violations and the AVX2 prover matched the producer of
the 33,978-byte fixture byte for byte. All three builds passed eight
negative checks per CPU. The normal submission still selects master.

## Previous result with the compact matrix cache

**14/11/9 projects to 69.83–72.10 ms on Yukon.** It needs another
8.3–11.2% reduction for 64 ms and 21.2–23.7% for 55 ms. There is
no official candidate timing or completed clean comparator replay.

### Compact matrix cache

[The evaluator](DynamicMatrix76Fast.lean) packs the nine used blocks
of high Y coordinates into 9,216 slots, down from 18,432. It computes
other indices from their original factors. The proof covers all
indices. On the same signed proof, 100 alternating warm pairs gave
small savings with limited evidence of a consistent speedup.

| CPU | Before ms | After ms | Median paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|
| 4 | 38.245 | 38.169 | 0.109 | 52/100 |
| 19 | 60.938 | 60.769 | 0.154 | 58/100 |

The fresh medians below use nine processes per build and CPU. The
projection uses the same-core reference rebuilt from accepted #1053
and its [61.964633 ms Yukon result](../../packed674/unified/Release1053.md).

| CPU | #1053 ms | Master ms | Candidate ms | Projected ms | Above cap ms |
|---|---:|---:|---:|---:|---:|
| 4 | 35.721 | 48.170 | 41.564 | 72.10 | 8.10 |
| 19 | 56.301 | 75.503 | 63.447 | 69.83 | 5.83 |

The candidate times in run order were

- CPU 4 — 40.432, 41.564, 42.763, 43.170, 40.089, 41.421, 43.582, 99.175, 39.904 ms.
- CPU 19 — 64.417, 63.447, 63.409, 153.833, 150.641, 63.288, 63.186, 63.538, 63.287 ms.

Both local medians improved slightly. The #1053 baseline also got
faster, so the projections increased. The smaller cache is retained
for its lower slot count. None of the slow checks were excluded.

The incremental build through `Solution` and Gate passed. The packed
Lean files matched the build, the quick source check found no violations
and the linked AVX2 prover was unchanged. Each badge passed all eight
negative checks per CPU. The archive SHA-256 is
`4aae12df6ba7212fd5a7eb1bb942bea40bda827ce848bc7b9b58008ecda79a22`.

### Local system time

The [parent-side diagnostic](reader_schedule76.py) reads host-wide Linux
memory counters outside the measured interval. Other processes can
contribute. Each of the 12 instrumented candidate checks across the two
cores coincided with four transparent huge-page fallbacks and 12 failed
compaction attempts. System CPU time varied from 0 to 100 ms.

A separate system-call trace of five checks of the preceding build
showed a huge-page request at startup. The measured file and memory
calls between warm-up and acceptance totaled at most 0.129 ms per check,
even when the badge took over 130 ms. This trace did not measure the
cost of handling page faults.

A local control alternated 12 fresh CPU 4 processes in ABBA order.
A disabled transparent huge pages for the diagnostic process and its
child only, using Linux PR_SET_THP_DISABLE before launch. B kept the
default. All 12 checks accepted and recorded 1,508 minor faults.

| Local diagnostic | Median ms | Range ms | Host compaction failures per check |
|---|---:|---:|---:|
| Disabled | 39.372 | 38.754–40.412 | 0 |
| Default | 42.978 | 41.027–86.000 | 12 |

This suggests a contribution from local memory compaction. The sample
is small and the host counters do not establish attribution for any
single check. Neither the submission nor the harness changes huge-page
settings. The diagnostic times are excluded from all projections.

### Direct message windows and second-basis scaling

[The window fold](Sponge76.lean) reads both neighbors directly from the
previous array. Its [equivalence proof](Sponge76Message.lean) covers
every in-range index, and out-of-range lookups still evaluate the
original function. [The matrix evaluator](DynamicMatrix76Fast.lean)
uses the existing proved multiplication by the second basis vector.
When both arrays have 8,192 entries it concatenates them in code order.
All other lengths use the original table builder.

The paired test alternates two warm processes in ABBA order for 100
checks each. The baseline includes the grouped spans and master row
code. A positive paired saving favors the change.

| Change | CPU | Before ms | After ms | Paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|---:|
| Direct windows and basis tables | 4 | 38.902 | 38.385 | 0.488 | 62/100 |
| Direct windows and basis tables | 19 | 62.214 | 61.078 | 1.063 | 90/100 |
| Discarded nine-product gather | 4 | 38.932 | 40.746 | −1.724 | 5/100 |
| Discarded nine-product gather | 19 | 62.131 | 66.628 | −4.462 | 2/100 |

I also tested pre-splitting each gather factor into nine words per
component and combining products only after each dot product. The
isolated AVX2 loop was faster with prepared inputs. The Gate-built
verifier was slower with preparation included. Nine fresh checks per
core had medians of 43.957 and 68.118 ms, projecting to 72.73 and
72.78 ms respectively. The release keeps the original gather loop.

### Fresh checks with the direct windows and basis tables

Each entry includes nine accepted first checks after the harness warm-up.
[The calibration](calibrate76.py) divides the candidate median by the
local rebuild of #1053 on the same core and multiplies by its recorded
Yukon time of 61.964633 ms. These are projections. The local badge
differs from the one measured on Yukon.

| CPU | #1053 ms | Master ms | Candidate ms | Projected ms | Above cap ms |
|---|---:|---:|---:|---:|---:|
| 4 | 36.531 | 48.309 | 42.468 | 72.03 | 8.03 |
| 19 | 58.081 | 75.223 | 63.545 | 67.79 | 3.79 |

The candidate times in run order were

- CPU 4 — 40.465, 40.084, 40.218, 42.468, 40.785, 99.299, 96.593, 91.541, 99.581 ms.
- CPU 19 — 63.268, 133.399, 62.907, 64.467, 63.061, 63.405, 63.731, 63.547, 63.545 ms.

All four CPU 4 checks above 90 ms had 60 ms of system CPU time at
10 ms resolution. They had 1,489 minor faults, no major faults and
less than 0.3 ms of runnable wait each. CPU 19 also had a 134.732 ms
reference check. No outliers were discarded.

The packaged Lean sources matched the incremental build through
`Solution`. Gate passed with the standard three axioms. The quick
source check found no violations. Each badge passed the eight rejection
checks on both cores. The linked AVX2 prover matched the previous
replayed stream byte for byte. The candidate still has 33,978 proof
bytes and 989 oracle calls. The archive SHA-256 was
`b64c67e0e78c19fa68b7370bdbc127390ca649fb9fdd9348f9a69d0b928e1e1b`.
This validation does not include a new full comparator replay.

## Earlier result with grouped spans and master row code

**Grouping input spans and restoring master's row and batch code puts
14/11/9 at an estimated 68.72–70.86 ms on Yukon.** The fresh local
medians were 11.3–14.6% faster than master. Reaching 64 ms needs a
further 6.9–9.7% reduction. Reaching 55 ms needs 20.0–22.4%. These
estimates use the local rebuild of [accepted #1053](../../packed674/unified/Release1053.md).
The historical badge and this rebuild differ. There is no official
candidate timing or completed clean kernel replay.

### Grouping the typed input spans and restoring master's row code

The [projection](Projection76.lean) handles 449-word input spans with
a four-word prefix, 27 groups of 16 words and a thirteen-word suffix.
The fast path checks the length, source alignment and destination range.
[Its equivalence proof](ReaderLog76.lean) uses the same aligned product
as the sponge. All other spans use the existing segment evaluator.
Evaluating the guard in Lean gave 17 hits with destinations 573842 to
581042, step 450. Each hit replaces 449 gathered products with 87 and
prepares 27 source page weights. Across the four twists this removes
24,616 gathered products before accounting for the new page weights.

The [packager](pack_lean76.py) now explicitly selects master's
[SpeedRows](../internal/SpeedRows.lean) and
[SpeedFront](../internal/SpeedFront.lean). The previous archive inherited
both from the staged base. The row evaluator uses a second geometric
recurrence in place of its 64-term scalar product.
[Capture](Capture76.lean) calls the shared-power batch evaluator.
The new batch equivalence is used in [CaptureTwin](CaptureTwin76.lean).
The generated badge calls both the second recurrence and the cached
batch power function. The public layout still has its own sponge and
typed projection.

A is the preceding matrix build, B adds grouping, and C adds the two
master optimizations. Each row gives warm medians and the median of
the paired differences. Each process checked the same signed file after
an initial untimed check, alternating order for 100 pairs.

| Change | CPU | Before ms | After ms | Paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|---:|
| A to B | 4 | 39.865 | 39.326 | 0.259 | 57/100 |
| A to B | 19 | 63.336 | 62.580 | 0.778 | 83/100 |
| B to C | 4 | 42.278 | 41.708 | 0.617 | 85/100 |
| B to C | 19 | 62.609 | 62.150 | 0.409 | 73/100 |

A separate test started three new processes per round and rotated the
startup order. Each process checked 50 proofs after the initial check.
The table reports median paired savings in ms. All six rounds favored
the combined build. Differences between separate medians can differ
from the median of paired differences.

| CPU | Startup order | A to B | B to C | A to C |
|---|---|---:|---:|---:|
| 4 | C B A | 0.352 | 0.740 | 1.242 |
| 4 | B A C | 0.657 | 0.535 | 1.272 |
| 4 | A C B | 0.802 | 0.191 | 0.851 |
| 19 | C B A | 0.574 | 0.770 | 1.295 |
| 19 | B A C | 1.062 | 0.372 | 1.515 |
| 19 | A C B | 0.496 | 0.273 | 0.922 |

### Fresh-process calibration

[The calibration driver](calibrate76.py) ran nine fresh processes per
build and core. All 54 valid checks passed. Each build rejected eight
mutations per core. All observations count. The last column scales the
candidate median by 61.964633 divided by the local #1053 median.

| CPU | #1053 ms | Master ms | Candidate ms | Projected Yukon ms |
|---|---:|---:|---:|---:|
| 4 | 36.546 | 47.143 | 41.794 | 70.86 |
| 19 | 58.007 | 75.365 | 64.330 | 68.72 |

The 45-check warm profile on CPU 4 measured a 38.31 ms median.
The second-column loop fell from 1.33 to 0.44 samples per check from
B to C. The gather loop remained dominant at 8.04 samples per check.
A 300-check stack profile of A attributed 1,105 of 2,636 gather samples
to lane state, 345 to the page sums, 259 to the typed spans optimized
here, and 242 to the leading and trailing sponge input words. The timer
period was 1 ms. The counts for A describe the earlier build.

The incremental rebuild reached Solution. Gate passed with 120,330
constants and only propext, Classical.choice and Quot.sound. All 1,022
Lean sources (33,100,738 bytes) matched the packaged files. The archive
passed `rf-cert final --quick`. The linked AVX2 prover matched the
producer of the 33,978-byte fixture byte for byte. The verifier checks
reused the previously replayed stream and its 989-entry final trace.

## Previous matrix scan build

**The matrix changes put 14/11/9 at an estimated 69.78–70.65 ms on
Yukon.** The fresh local medians were 11.5–13.6% faster than master.
Reaching 64 ms needs a further 8.3–9.4% reduction. Reaching 55 ms needs
21.2–22.2%. The estimates use the local rebuild of
[accepted #1053](../../packed674/unified/Release1053.md) described below.
The historical badge and this rebuild differ. The official time is
unknown and clean kernel replay remains unverified.

### Matrix scan and selector sums

[The evaluator](DynamicMatrix76Fast.lean) accumulates both 64-bit halves
of the pattern sum directly. It still reads uncommon coefficients from
the original tap array. Missing common entries contribute zero. A second
loop carries six words for three selector sums and flushes them at row
boundaries and at the end. Both loops use the original array fold when
the size is at least 2³². The theorems `scanFast_eq` and `grouped_eq`
cover arbitrary pattern and group arrays, including empty inputs.

A version with several recursive branches passed standalone kernel replay
of the matrix module but Gate rejected it for deep recursion. Another
version passed Gate but repacked the six words on every iteration and
lost 0.756 and 0.892 ms per paired check on CPUs 4 and 19. The retained
version makes one recursive call and updates the six words directly.
The generated C for the inner row loop contains no constructor allocations.
The called row-finishing function still allocates.

For each pair the two builds checked the same 33,978-byte signed fixture.
The order alternated after the initial check. The scan comparison uses
the preceding projection build as its control. The row comparison uses
the scan-only build. The small row-only differences are inconclusive.

| Change | CPU | Before ms | After ms | Median paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|---:|
| Scan | 4 | 40.385 | 39.986 | 0.600 | 67/100 |
| Scan | 19 | 64.568 | 63.388 | 1.137 | 87/100 |
| Rows | 4 | 39.635 | 39.623 | 0.093 | 52/100 |
| Rows | 19 | 63.285 | 63.276 | 0.055 | 57/100 |
| Both | 4 | 40.238 | 39.655 | 0.480 | 126/200 |
| Both | 19 | 64.561 | 65.205 | −0.701 | 54/200 |

The longer comparison on CPU 19 reversed the sign seen in the two
separate experiments. Each of these initial tests kept one pair of
processes alive for all iterations. The number of pairs measures
within-process repeatability and cannot establish the variation between
fresh processes.

A follow-up used three fresh sets of processes per core. Each set ran
50 checks per version with order reversed on alternating rounds.
The table reports median paired savings in ms. A positive value means
the change was faster. A is the preceding projection build, B adds the
scan and C adds the row change. All six sets favored C over A. The scan
accounted for most of the gain. The row change alone was inconsistent
and should receive no independent credit in projections.

| Core | Startup order | Scan A to B | Rows B to C | Combined A to C |
|---|---|---:|---:|---:|
| 4 | C B A | 0.533 | 0.244 | 0.629 |
| 4 | B A C | 0.945 | −0.062 | 0.957 |
| 4 | A C B | 0.915 | −0.311 | 0.513 |
| 19 | C B A | 1.024 | 0.338 | 1.439 |
| 19 | B A C | 1.580 | 0.006 | 1.569 |
| 19 | A C B | 1.198 | −0.156 | 1.023 |

### Fresh-process calibration

[The calibration driver](calibrate76.py) measured nine fresh processes
per build and core on the matched AVX2 fixtures. Medians are in ms.
The last column is 61.964633 times the local candidate median divided
by the local #1053 median. All 54 valid checks passed. Each build
rejected all eight mutations on both cores. No data were removed.
The candidate took 74.92 and 96.78 ms on two CPU 4 checks and 115.62 ms
on one CPU 19 check. CPU 4 also had a 104.41 ms #1053 check.

| CPU | #1053 | Master | Both changes | Projected Yukon |
|---|---:|---:|---:|---:|
| 4 | 37.327 | 48.090 | 42.560 | 70.65 |
| 19 | 57.790 | 75.312 | 65.083 | 69.78 |

The 45-check warm profile on CPU 4 measured a 38.84 ms median.
The scan fell from 1.13 to 0.49 samples per check and the row loop
from 1.64 to 1.27. The gather loop remained dominant at 8.60 samples
per check. Sampling uses a 1 ms timer.

The incremental rebuild reached Solution. Gate passed with 120,298
constants and only propext, Classical.choice and Quot.sound. All
1,022 packaged Lean files (33,093,167 bytes) matched the tested sources.
The archive passed `rf-cert final --quick` and linked the same AVX2
prover as the matched 33,978-byte fixture. These measurements reuse
the signed proof from the previously replayed stream.

## Previous projection build

**The two projection changes put 14/11/9 at an estimated 71.18–72.39 ms
on Yukon.** Fresh local medians improved by 11.6–12.2% versus master.
Reaching 64 ms needs a further 10.1–11.6% reduction. Reaching 55 ms
needs 22.7–24.0%. The estimates use the local rebuild of
[accepted #1053](../../packed674/unified/Release1053.md) described below.
The historical badge and this rebuild differ. The official time is
unknown and clean kernel replay remains unverified.

### Sharing adjacent message windows

[The evaluator](Sponge76.lean) folds a vector of consecutive values
against the four coordinates of each equality table. A stage combines
two entries at distance 1, 2, 4 or 8 using `a + x * (a + b)`.
Over this binary field the result is `(1 + x) * a + x * b`.
[The proof](Sponge76Message.lean) shows that the recursive computation
equals the original dot product and that both message windows give the
original lane value. The old implementation gathered 16 products per
window for 18 inner and 17 outer reads. The new one uses 87 inner and
79 outer combinations, plus 34 and 32 base values respectively.

An initial implementation generated closures that rebuilt both tables
on lookup. Its diagnostic median was 541 ms during a concurrent build.
The revised version passes completed tables to separate readers. The
generated C builds the inner and outer tables once each. The 45-check
profile median was 39.71 ms on CPU 4. The gather loop still accounted
for 8.04 samples per check at a 1 ms sampling period.

The incremental build reached Solution. Gate passed with 120,257
constants and only propext, Classical.choice and Quot.sound. All 1,022
Lean sources (33,087,517 bytes) matched the packaged files. The archive
passed `rf-cert final --quick`. The AVX2 prover matched the producer
of the replayed fixture byte for byte. This was a verifier rerun on
that signed proof. No new prover stream was required.

The paired comparison used the page cache in both builds. It alternated
their order for 100 pairs on each core.

| CPU | Before ms | After ms | Median paired saving ms | Pairs faster |
|---|---:|---:|---:|---:|
| 4 | 40.699 | 40.231 | 0.577 | 65/100 |
| 19 | 64.992 | 64.419 | 0.579 | 80/100 |

[The calibration driver](calibrate76.py) measured nine fresh processes
per build and core. All 54 valid checks accepted. Each build rejected
eight mutations per core. All times are medians in ms except for the
last column, which scales the candidate by the historical #1053 ratio.

| CPU | #1053 | Master | Both changes | Projected Yukon |
|---|---:|---:|---:|---:|
| 4 | 37.038 | 49.280 | 43.272 | 72.39 |
| 19 | 57.856 | 75.193 | 66.462 | 71.18 |

The candidate had two slow observations on each core (93.03 and 85.11 ms
on CPU 4, 131.26 and 111.72 ms on CPU 19). Master had two on CPU 4
(108.85 and 99.69 ms). All observations count. The 111.72 ms check
used about 50 ms of system CPU time. The cause remains unresolved.

### Sharing the 27-group page sums

The 17 bottom lanes have 32 nonempty products with a 27-term page sum.
The low four bits of the starting group select one of 16 alignments.
Each touches at most three pages. [The evaluator](Sponge76.lean) splits
the 27 terms at the two page boundaries and shares the partial sums.
It gathers 432 products per bottom row instead of 864, then multiplies
by two or three high weights per read. The generated badge builds the
bank once per bottom layer. [The proof](Sponge76Carry.lean) covers the
zero-length third piece and carries into the next page.

The incremental build reached Solution. Gate passed with 120,233
constants. The 1,022 packaged Lean files matched the build, and the
quick check linked the same AVX2 prover. The verifier used the existing
33,978-byte matched proof. In 100 warm pairs against the shared matrix
build, the median paired savings were 0.360 ms on CPU 4 (62 wins) and
0.853 ms on CPU 19 (86 wins).

Each row below uses nine fresh processes per build. The projection is
61.964633 ms times the candidate median divided by the local #1053
median. CPU 4 includes an 81.76 ms candidate check and a 92.20 ms
reference check. CPU 19 includes 122.39 and 125.68 ms candidate checks.
No observations were removed. All valid checks accepted and each
build rejected all eight mutations on both cores.

| CPU | #1053 ms | Master ms | Candidate ms | Projected ms |
|---|---:|---:|---:|---:|
| 4 | 36.885 | 47.865 | 44.029 | 73.97 |
| 19 | 58.198 | 75.187 | 67.454 | 71.82 |

## Previous matrix build

**The shared matrix calculation projects to 71.52 ms from CPU 4 and
73.28 ms from CPU 19.** The estimated reductions still needed to meet
64 ms are 10.5% and 12.7%. These estimates use the local rebuild of
[accepted #1053](../../packed674/unified/Release1053.md) described below.
Neither a clean comparator pass nor an official timing is available.

### Sharing three-column patterns

[The plan](DynamicMatrix76.lean) extracts two candidate patterns from
indices 15,847 and 16,300. Each pattern is split into three lists by
low X coordinate. The plan uses the shared calculation only if expanding
the lists reproduces the entire ordered array of indices and coefficients,
and all three X coordinates fit in seven bits. The indices are hints.
A failed check takes the original scan. In the actual template each
candidate matches 126 patterns of 128 taps.

[The evaluator](DynamicMatrix76Fast.lean) computes the six Y sums once
per point. It multiplies each triple of sums by the three corresponding
X weights. For the matched patterns the previous scan used 31,752
general tap multiplications plus 504 special taps. The new calculation
uses 256 products for the sums and 756 to combine them. The theorem
`runPattern_eq` proves equivalence for all 41-coordinate points. The
original path still covers other lengths. Gate passed with 120,202
constants and the three expected axioms. The incremental rebuild
reached Solution. The 1,022 packaged Lean files total 33,080,408 bytes
and matched the tested files exactly. The archive passed
`rf-cert final --quick`. The linked AVX2 prover was identical to the
producer of the 33,978-byte fixture below. This revision reused that
signed file and its 989 trace entries.

### Paired and fresh-process checks

Both candidates used the same signed file. The warm diagnostic alternated
previous/new/new/previous for 50 cycles after checking one proof per
process. On CPU 4 the sampled time in the inner scan fell from 1.96 to
1.00 samples per check across the two 45-check profiles.

| CPU | Previous warm median | New warm median | Median paired saving | Pairs faster |
|---|---:|---:|---:|---:|
| 4 | 45.904 ms | 44.941 ms | 0.998 ms | 90/100 |
| 19 | 67.531 ms | 66.131 ms | 1.344 ms | 87/100 |

[The calibration driver](calibrate76.py) ran the same three builds in
each batch. These are fresh-process medians in ms. All valid checks
accepted and each build rejected all eight mutations in each batch.

| CPU and batch | Checks per build | #1053 | Master | Candidate | Projected candidate |
|---|---:|---:|---:|---:|---:|
| 4 | 9 | 38.228 | 48.503 | 44.121 | 71.52 |
| 19 first | 9 | 58.229 | 75.289 | 124.539 | 132.53 |
| 19 repeat | 9 | 57.854 | 75.244 | 68.270 | 73.12 |
| 19 pooled | 18 | 58.010 | 75.246 | 68.608 | 73.28 |

Six candidate checks in the first CPU 19 batch exceeded 110 ms. No
observations were discarded. A diagnostic of ten further first checks
found that the three checks over 120 ms recorded 60–70 ms of system
CPU time. All ten had 1,476 minor faults and no major faults. The
[local scheduler diagnostic](reader_schedule76.py) now records those
counters outside the measured interval, at 10 ms CPU accounting
resolution on this machine. In the repeat batch the 130.60 ms check
recorded 70 ms of system CPU time and 0.51 ms of runnable wait.
The underlying cause is unconfirmed. The full wall time counts.

## Previous candidate and calibration reference

**The source-matched #1053 calibration projects 73.97–77.99 ms for
14/11/9, above the 64 ms cap.** Earlier estimates based on a direct
ratio to master are superseded. Current master is itself substantially
slower locally than the release that measured 61.964633 ms on Yukon.

I rebuilt the [accepted #1053](../../packed674/unified/Release1053.md)
Lean tree from `9197801`. Its Git tree under `submissions/final/lean`
is `8a3e9955d815a28a83be93ddfa49fcae15d1d80c`, identical to the Lean
subtree of accepted submission `e88fd73d7a85500763683a9f50cd4c3b9f346f39`.
The build covered 483 modules through Solution. Gate passed with 89,872
constants. The locally linked reference verifier has SHA-256
`376b2273002b0aef44fa4a7f45632a27992ba886313d48ca2aa81f99d4acd28e`,
different from the published badge hash. Both binary differences and
the fresh proof draw limit the precision of this calibration.

### Three-terminal AVX2 stream

The [stream driver](signed_stream.py) used `MATCHED76=1 REFERENCE1053=1`
and a new signing service. The historical terminal was staged from
`9197801` with fast11, first search, compact bundle and pipeline enabled.
The 5,842,874 matrix bytes match its release assembly. The historical
native code used the same local Rust borrow correction and [AVX2
adapter](native76.sh) as master. All three builds share the intermediate
assembly, dispatch, handoff, Q blobs and setup tables. The stream ran
on CPUs 0,2,4,6,8,10,12,13. It shared steps 1–15 and ran each terminal
on the same step-15 proof, statement, key and final leaf. The first 15
steps took 810.114 s timed and 800.285 s secure. Each row includes that
prefix. All 18 output files matched their secure replays byte for byte,
with 35 signatures, 35 replays and zero refusals or mismatches.

| Build | Timed step 16, s | Secure step 16, s | Timed total, s | Proof bytes | Signed bytes | Queries | Local product |
|---|---:|---:|---:|---:|---:|---:|---:|
| #1053 | 15.765 | 31.299 | 825.879 | 40,432 | 180,191 | 1,126 | 33,391,941 |
| Master | 13.664 | 19.831 | 823.778 | 39,655 | 176,775 | 1,115 | 32,666,932 |
| 14/11/9 | 13.845 | 19.187 | 823.959 | 33,978 | 155,899 | 989 | 27,996,477 |

This draw saved 5,677 bytes and 14.30% of the local product versus
master. The candidate's proof on the [previous draw](Matched76.md)
was 34,253 bytes. The local product does not predict the official score.

### Fresh-process verification

The [calibration driver](calibrate76.py) takes the loader, stream directory,
reference, master and candidate executables, in that order. Run it from
the repository root pinned to one core after secure replay. Each build
gets three separate fresh checks followed by six alternating fresh
checks. For each of the two alternating batches the schedule runs a
list of three builds, its reverse, then the original list. The second
batch swaps candidate and reference. All checks include the warm-up.
All 54 valid checks accepted and each verifier rejected eight mutations
on each core. All times below are ms.

| Core | Build | Separate | Alternating | Reverse alternating | Median | Projected |
|---|---|---|---|---|---:|---:|
| 4 | #1053 | 36.935, 38.210, 37.512 | 36.965, 35.438, 36.387 | 38.991, 38.341, 36.800 | 36.965 | 61.96 |
| 4 | Master | 46.765, 100.888, 46.879 | 99.609, 49.583, 48.027 | 49.219, 48.241, 49.811 | 49.219 | 82.50 |
| 4 | 14/11/9 | 78.955, 46.371, 43.957 | 43.634, 46.527, 48.337 | 47.238, 45.249, 77.999 | 46.527 | 77.99 |
| 19 | #1053 | 58.089, 57.548, 58.347 | 57.696, 58.554, 58.300 | 58.482, 57.523, 58.005 | 58.089 | 61.96 |
| 19 | Master | 75.321, 75.171, 75.182 | 75.284, 75.364, 74.811 | 75.125, 75.054, 75.388 | 75.182 | 80.20 |
| 19 | 14/11/9 | 70.198, 69.332, 69.252 | 114.597, 69.396, 69.453 | 69.344, 69.209, 69.088 | 69.344 | 73.97 |

Each projection uses 61.964633 times the local build median divided
by the local #1053 median on the same core. This gives local 64 ms
targets of 38.180 and 59.997 ms, requiring reductions of 17.94% and
13.48%. For 55 ms the targets are 32.811 and 51.560 ms. The candidate
has no official Yukon timing and no clean comparator pass.

A separate CPU 4 repeat with the calibration driver produced medians
of 36.648, 48.908 and 46.587 ms respectively. The 14/11/9 estimate
was 78.77 ms on that repeat.

### Matched profiles

Sampling 200 repeated checks per build on CPU 4 after the first check
gave the following inclusive stack counts per check. The timer period
is 1 ms. Rows can overlap and the samples include profiling overhead.

| Operation | #1053 | Master | 14/11/9 |
|---|---:|---:|---:|
| Total | 35.89 | 48.04 | 42.91 |
| Projection | 13.95 | 27.60 | 21.68 |
| Matrix evaluation | 3.79 | 6.46 | 8.87 |
| Paired accumulator | 9.56 | 8.41 | 8.33 |
| Gather inner loop | 5.67 | 5.50 | 11.09 |

The projection is the largest difference from #1053. Its gather loop
is also the largest single sampled function in 14/11/9. Matrix
evaluation adds another 5.08 samples per check versus #1053. The
candidate saves work in the paired accumulator. The most useful
comparison for future changes is against both master and #1053.

## Earlier upper-row measurements using the master proxy

**The earlier master-based ratios projected to 57.03–59.12 ms on Yukon.**
The estimated margin is 4.88–6.97 ms against 64 ms. This leaves another
3.6–7.0% reduction to reach 55 ms. No official timing is available.

The reference is [accepted #1053](../../packed674/unified/Release1053.md)
at 61.964633 ms. The local master control is newer. In particular,
`4fd2814` changed shared diagonal evaluation after the accepted tree
`9197801`. Applying the historical time to the local new/master ratios
assumes those differences do not materially affect the calibration.
The [older private calibration](Release76.md#yukon-projections) gives
72.27 and 70.66 ms instead. The available data cannot establish
compliance or a probability of exceeding the cap.

### Skipping unused upper-layer gathers

The [upper row](Sponge76.lean) needs the state point, column and padding.
It no longer prepares the 256 digit weights or the input gathers used
by the lower layer. [The proof](Sponge76Route.lean) shows that the
full eight-coordinate weight sum is one and that the first 128 weights
sum to the weight for coordinate seven at zero. Short points retain the
original padding calculation. `upperLayer_eq` and `upperPart_eq` connect
the specialized path to the original row and endpoint contribution.
The original endpoint constructor is still used by the general path.

Each build and core had nine fresh checks in three batches. The first
alternated builds, the second ran separate triples, and the third reversed
the order of the candidates in the first batch. All timings are in ms.

| CPU | Build | Alternating | Separate | Reverse alternating | Median |
|---|---|---|---|---|---:|
| 4 | Upper row | 46.191, 49.475, 56.913 | 44.257, 46.564, 44.917 | 46.776, 49.250, 44.221 | 46.564 |
| 4 | Previous | 44.779, 46.785, 44.733 | 44.939, 46.697, 44.448 | 45.344, 91.361, 44.666 | 44.939 |
| 4 | Master | 49.172, 48.807, 48.170 | 107.642, 48.030, 47.473 | 48.827, 53.565, 48.065 | 48.807 |
| 19 | Upper row | 69.788, 115.198, 127.721 | 70.178, 122.674, 69.863 | 70.345, 70.154, 116.102 | 70.345 |
| 19 | Previous | 118.201, 117.686, 72.132 | 114.016, 70.926, 71.104 | 71.187, 121.836, 135.357 | 114.016 |
| 19 | Master | 76.460, 76.437, 76.189 | 75.878, 76.276, 76.854 | 76.000, 77.655, 76.606 | 76.437 |

CPU 4 regressed by 1.63 ms versus the previous fresh median. Five of
nine previous CPU 19 checks exceeded 110 ms. To isolate the code change,
a separate diagnostic kept both badges resident on one core, checked the
same signed proof once on each, then repeated previous/new/new/previous
50 times. Each pair compares adjacent checks in either order.

| CPU | Previous warm median | Upper row warm median | Median paired saving | Pairs faster |
|---|---:|---:|---:|---:|
| 4 | 43.304 ms | 42.617 ms | 0.749 ms | 74/100 |
| 19 | 68.953 ms | 67.720 ms | 1.253 ms | 86/100 |

Both paired tests favor the change. The fresh-process evidence remains
mixed, and only the fresh checks enter the Yukon projections.

The incremental rebuild through Solution passed. Gate checked 120,171
constants with only propext, Classical.choice and Quot.sound. All valid
inputs passed and each build rejected eight mutations on each core.
The archive passed `rf-cert final --quick`. Its 1,022 Lean files
(33,076,549 bytes) matched the tested sources. Its linked AVX2 prover
matched the producer of the signed final fixture. The full stream and
clean comparator were not rerun for this revision.

## Previous candidate with prepared page weights

**The matched Yukon projection is 56.35–57.73 ms.** That leaves
6.27–7.65 ms below the 64 ms cap. Reaching 55 ms would require
another 2.4–4.7% reduction under this calibration. No Yukon run
has measured this candidate.

### Preparing the five sponge page weights

[The evaluator](Sponge76.lean) used to compute the same eight-coordinate
digit product five times per layer. Its generated page callback also
constructed the one-bit lookup twice and the remaining table once per
page. Passing both completed tables to `fillStateWeights` makes the
generated code build each table once per layer. The digit product and
the common scale and padding are also outside the page callback.
[The proof](Sponge76Rows.lean) relates the resulting lane computation
to the original sum for both layers.

The CPU 4 median of 45 warm checks went from 43.518 ms to 43.206 ms
after moving the digit product. Moving the remaining table construction
brought it to 42.460 ms. The table below reports the more relevant
fresh-process checks. Each process runs the warm-up first. The first
alternating batch used candidate, master, previous, then the reverse,
then the initial order. The second alternating batch swapped the roles
of the candidates. Both candidates used the identical signed final file.
Every observation contributes to its build's nine-check median.

| CPU | Build | Alternating, ms | Separate, ms | Reverse alternating, ms | Median, ms |
|---|---|---|---|---|---:|
| 4 | Prepared | 49.021, 72.438, 44.171 | 79.896, 45.088, 44.018 | 45.040, 46.414, 45.230 | 45.230 |
| 4 | Previous | 49.389, 48.173, 48.740 | 45.055, 48.052, 50.591 | 47.124, 45.875, 49.510 | 48.173 |
| 4 | Master | 52.616, 50.083, 50.814 | 47.830, 47.317, 50.647 | 48.813, 49.736, 48.905 | 49.736 |
| 19 | Prepared | 70.730, 71.520, 70.761 | 109.747, 71.561, 70.883 | 70.700, 70.798, 70.718 | 70.798 |
| 19 | Previous | 73.031, 71.571, 72.175 | 72.036, 110.300, 73.240 | 73.416, 103.049, 72.493 | 73.031 |
| 19 | Master | 75.951, 75.586, 75.997 | 77.506, 77.770, 77.774 | 76.287, 75.980, 75.854 | 75.997 |

The new median is 6.1% lower than the previous build on CPU 4 and 3.1%
lower on CPU 19. Multiplying the new/master median ratios by the
[historical Yukon time](../../packed674/unified/Release1053.md) of
61.964633 ms gives 56.35 and 57.73 ms. On CPU 4 the first alternating
batch alone projects to 59.78 ms. The older [private
calibration](Release76.md#yukon-projections) gives 70.20 and 71.12 ms
from the nine-check medians. These estimates remain hardware dependent.

All valid checks accepted, and all three builds rejected eight mutations
on each core. The incremental rebuild through Solution passed. Gate
checked 120,164 constants with only propext, Classical.choice and
Quot.sound. The 1,022 Lean files total 33,074,215 bytes. The archive
passed `rf-cert final --quick` and its linked AVX2 prover matched the
original stream producer byte for byte. This test reused its signed final
proof. A clean comparator pass remains outstanding.

## Prior candidate with shared input products

**The matched Yukon projection is 59.27–60.66 ms.** The margin against
64 ms is 3.34–4.73 ms. The candidate has no Yukon measurement. Reaching
55 ms would require another 7.2–9.3% cut under this calibration.

Each entry below is a fresh process with a warm-up. The first three
checks alternate all three builds in forward, reverse and forward
order. The last three run each build separately. Medians use all six
observations, including outliers. Both candidates use the same signed file.

| CPU | Build | Alternating checks, ms | Separate checks, ms | Median, ms |
|---|---|---|---|---:|
| 4 | Cached input | 80.432, 47.206, 47.456 | 46.047, 49.388, 66.945 | 48.422 |
| 4 | Previous | 48.340, 46.789, 48.703 | 46.813, 49.820, 50.333 | 48.521 |
| 4 | Master | 49.442, 48.859, 49.478 | 104.051, 49.869, 47.839 | 49.460 |
| 19 | Cached input | 73.153, 73.402, 73.469 | 72.740, 72.607, 72.452 | 72.947 |
| 19 | Previous | 137.011, 107.788, 74.135 | 72.802, 73.804, 74.013 | 74.074 |
| 19 | Master | 76.790, 76.226, 76.208 | 76.090, 76.529, 76.302 | 76.264 |

The median improvement over the previous candidate is 0.2% on CPU 4
and 1.5% on CPU 19. The CPU 4 difference is small relative to run
variation. All three builds accepted all valid inputs and rejected eight
mutations per core. Multiplying the candidate/master ratios by the
[historical Yukon time](../../packed674/unified/Release1053.md) of
61.964633 ms gives 60.66 and 59.27 ms. The older [private
calibration](Release76.md#yukon-projections) gives 75.16 and 73.28 ms.
The matched run controls for current local performance. Neither
calibration establishes compliance.

The incremental rebuild through Solution passed. Gate checked 120,162
constants with only propext, Classical.choice and Quot.sound. The
archive includes the range-check change described below and contains
1,022 Lean files totaling 33,073,925 bytes. It passed `rf-cert final
--quick`. The AVX2 prover binary matches the one used for the matched
stream. This revision rechecked the saved final proofs. It has no fresh
full-stream or clean comparator result.

### Sharing input digit products

[The sponge evaluator](Sponge76.lean) reads 17 input lanes at a stride
of 450 words. Modulo 16 this advances by two, so the low-digit products
repeat after eight lanes. The bottom layer now computes all eight pairs
once and passes the completed array to the lane loop. If the destination
is aligned, the second factor has length zero and the loop skips its
27-term page product. The top layer needs no input and receives an
empty array. `inputWith_eq` proves the cached calculation for every lane,
and `layer_spec` proves equivalence for both layers.

Two earlier versions put the work inside the lane loop in generated C.
The first used a local binding, and the second used a function argument
that rebuilt the table in a callback. Gate now emits the only call to
`splits` in `Sponge_layer`. The table saves 144 low-digit terms and
54 page terms per bottom layer, or 25,344 gather terms over 32 rows
and four twists. These are counts from the code.

| CPU 4 diagnostic | Median of 45 warm checks, ms | Dot-loop samples per check |
|---|---:|---:|
| Previous | 45.544 | 12.00 |
| Local binding, discarded | 49.498 | 17.13 |
| Callback, discarded | 50.224 | 16.47 |
| Explicit array | 43.518 | 11.00 |

### Previous candidate before sharing input products

The clean local harness produced the verifier. **Its certificate is
provisional because kernel replay timed out.** The prior verifier
projects to 58.97–59.95 ms against the 64 ms Yukon cap. A 55 ms target
would require another 6.7–8.3% reduction using this calibration.
No official run has measured this candidate.

| Core | Harness verifier, fresh checks in ms | Master, fresh checks in ms |
|---|---|---|
| 4 | 54.907, 51.483, 48.501 | 73.964, 52.545, 86.445 |
| 19 | 74.776, 73.972, 73.344 | 77.388, 76.185, 75.731 |

The highest logged candidate startup was 13.710 s. All valid proofs
were accepted. Both builds rejected all eight negative cases per core.
The latest CPU 4 control has two unusually slow checks. To limit their
effect I pooled these triples with the six previous checks per build
and core below. The binaries and signed files match exactly across
those runs. The nine-check candidate and master medians are 50.007
and 52.545 ms on CPU 4, and 73.972 and 76.454 ms on CPU 19. Multiplying
their ratios by the [historical Yukon time](../../packed674/unified/Release1053.md)
of 61.964633 ms gives the projections above. Using only the last
triples gives 43.13 and 60.16 ms, illustrating the instability of
the CPU 4 control. The older [private calibration](Release76.md#yukon-projections)
gives 77.6 and 74.3 ms. This uncertainty remains material.

### Clean local certificate preflight

The [revised extractor proof](ExtractChild76Branch.lean) composes the
front and descent using abstract programs and an explicit equality with
the decoder. The concrete decoder is substituted only after this step.
This avoided a kernel recursion error in `child_stack` at 64 MiB stack
size. The earlier incremental build used a 512 MiB stack. Gate generated
byte-identical C and the resulting verifier was also byte-identical.
Its SHA-256 is `15695dc871b6d4ef4230cc8521ac722554fd3885658ef9060630727dcf8470ed`.

The direct local `harness/evaluate.py cert` run on an empty build tree
was **provisional**. The sole recorded reason was incomplete kernel replay.

| Stage | Elapsed s | Season cap s | Result |
|---|---:|---:|---|
| Lean build | 968.5 | 1,200 | Passed, including Solution |
| Comparator and Lean kernel | 600.0 | 600 | Timed out |
| Gate | 69.5 | 120 | Passed |
| Badge build | 85.0 | 180 | Passed |

This used the repository's `rf-yukon` Ubuntu environment and the same
Lean 4.36.0 binaries, organizer, manifest, Gate launcher, comparator
and season limits as the local certificate tools. The preflight used
six Lake workers on CPUs 0, 2, 4, 6, 8, 10, 12 and 14. The local
compiler launcher set `LEAN_NUM_THREADS=1`, `MALLOC_ARENA_MAX=2` and
`LEAN_STACK_SIZE_KB=16384` for radius modules, 65536 for other modules.
These settings allowed the radius proofs to fit the 12 GiB address-space
limit while keeping enough stack for the extractor and cost proofs.
They are local diagnostics and are absent from the archive. The default
Nix `rf-cert final` launcher uses two Lake workers. The [earlier run
with that launcher](Matched76.md#clean-certificate-result) timed out
during the build. The new package passed `rf-cert final --quick`.

### Why replay is still over budget

[The module replay diagnostic](../RadiusReplay.lean) replayed all 1,024
submission modules from the clean build in dependency order on CPU 4.
It completed in 985.028 s. It imports external dependencies once and
replays all declarations in each module. The comparator separately
exports and checks the requested declarations against the challenge.
The diagnostic does not establish a comparator pass or its exact cost.

| Module prefix | Modules | Replay seconds |
|---|---:|---:|
| RadiusScalar0 | 23 | 146.983 |
| RadiusScalar1 | 19 | 190.755 |
| Other Radius | 121 | 92.360 |
| ColumnsGrid | 1 | 43.620 |
| PhysicalRows | 1 | 18.165 |
| ExtractChild76 | 15 | 19.111 |
| Sponge76 | 18 | 6.556 |
| OpeningTrace76 | 45 | 5.076 |
| DynamicMatrix76 | 24 | 3.064 |
| Other modules | 757 | 459.207 |

The individual module times exclude 0.131 s of driver overhead.
The two scalar families alone account for 337.738 s (34.3%).
The matrix and sponge modules together account for 9.620 s.
Further runtime optimization of the verifier is unlikely to remove
the certificate bottleneck.

### Checking range keys once per leaf

[The literal checker](../RadiusLiteralFast.lean) checks each leaf's
range keys once and passes that proof to every interval using the leaf.
[The generator](../radius_greedy.py) also specializes the soundness
theorem once per leaf. The 196 witnesses, selected tasks and 10,841
intervals are unchanged. Each interval still requires a kernel decision
on both endpoints. No extra axiom or native decision is used.

The resulting 1,022 Lean files occupy 33,072,128 bytes, down from
33,403,950. An incremental rebuild checked 45 modules through Solution
against the previous clean build. Gate passed with 120,155 constants
and generated byte-identical verifier C and link sources. The archive
passed `rf-cert final --quick` and the linked AVX2 prover was identical.
This is a proof-only change. The clean timings above refer to the prior
archive, and the new archive has no clean comparator result.

The 161 radius modules replayed in 415.108 s on CPU 4. Summed per-module
times fell from 430.098 to 415.082 s, a 3.5% reduction. The two scalar
families went from 337.738 to 319.928 s. The remaining modules were
outside this repeat. This diagnostic cannot certify a 600 s comparator
pass.

## Previous comparison on the same verifier

The paired-patch build projects to **59.96–60.07 ms** using six fresh
measurements per core and build with the same master controls. The 64 ms
cap has about 4 ms of projected headroom. The 55 ms target would require
another 8.3–8.5% reduction. This is a local estimate on one signed stream.
The candidate took 7.840–12.261 s to start in the six runs with startup
logging, within the 16 s limit. The AVX2 fixture still has 34,253 proof
bytes and 998 trace entries. Master has 39,719 bytes and 1,117 entries.

### Pairing dynamic patches

[The plan](DynamicMatrix76.lean) checks that neighboring patches select
the real and imaginary axes, have zero complementary components, and
share a coefficient index, selector and both high coordinates. The
condition excludes route offsets. The 32,812 patches in this template
yield 15,475 pairs and 1,862 singles. The new [scan](DynamicMatrix76Fast.lean)
adds the two low weights before multiplying by the common coefficient.
Each pair saves one scalar multiplication of a field element and one
update of the row accumulator. All unmatched patches still use the
original evaluator. The theorem `packPatches_eq` covers arbitrary lists,
coefficient values, weight tables and initial accumulator states.
[Compact decoding](DynamicMatrix76Compact.lean) constructs the plan
during setup. The template carries a proof linking it to the patch list.

| Core | Build | Alternating checks in ms | Separate checks in ms | Pooled median ms |
|---|---|---|---|---:|
| 4 | Candidate | 49.555, 51.036, 52.912 | 48.730, 46.419, 50.007 | 49.781 |
| 4 | Previous | 53.612, 52.022, 50.387 | — | 52.022 |
| 4 | Master | 47.582, 68.396, 50.523 | 52.369, 58.321, 48.034 | 51.446 |
| 19 | Candidate | 73.804, 74.500, 115.063 | 73.204, 129.100, 73.234 | 74.152 |
| 19 | Previous | 115.094, 143.547, 75.400 | — | 115.094 |
| 19 | Master | 76.516, 75.756, 79.167 | 147.035, 76.454, 76.043 | 76.485 |

Each alternating group ran candidate, master and previous, then the
reverse order, then the original order. Both candidates used identical
proof bytes. Each fresh process performed a warm-up before the timed
check. The projected time is [61.964633 ms](../../packed674/unified/Release1053.md)
times the pooled candidate/master ratio, with all observations retained.
Using only the alternating triples gives 62.59 and 60.33 ms. The two
slow previous-build runs on CPU 19 spent 114.65 and 142.93 ms scheduled.
These outliers make the apparent 35% improvement there unreliable.

On CPU 4 the array scan for dynamic patches fell from 1.22 to 0.73
samples per check. The repeated whole-verifier medians were 45.54 and
44.82 ms in the two profiles, compared with 45.32 and 44.63 before.
There is no clear whole-verifier improvement beyond timing noise.
The separate runs rejected all eight negative cases per core and build.

## Previous result after table sharing

The updated build projects to **59.98–60.30 ms** using master as the
Yukon reference. This leaves 3.70–4.02 ms below the 64 ms cap. Reaching
55 ms would require another 8.3–8.8% reduction. The slowest of the six
logged candidate startups was 12.364 s against the 16 s limit. The final
proof still has 34,253 bytes and 998 trace entries. Standalone Gate and
the quick package check passed. The clean certificate and official Yukon
timing remain outstanding.

### Fresh checks after table sharing

The first group alternates the two verifiers in fresh processes. The
second group runs the candidate on both cores, then master on both.
All times are local wall milliseconds including signed-file parsing.

| Core | Build | Alternating | Separate | Six-run median |
|---|---|---|---|---:|
| 4 | Candidate | 47.960, 48.132, 47.400 | 48.169, 47.385, 47.842 | 47.901 |
| 4 | Master | 48.621, 78.760, 68.137 | 98.548, 88.694, 87.370 | 83.065 |
| 19 | Candidate | 74.628, 74.364, 74.502 | 110.308, 74.422, 74.537 | 74.519 |
| 19 | Master | 76.926, 76.494, 77.511 | 76.238, 86.964, 76.844 | 76.885 |

The CPU 4 control slowed sharply. The two slow alternating master checks
spent 78.54 and 67.95 ms scheduled, with under 0.31 ms of runnable wait
each. The six-run control alone would imply an implausible 35.73 ms on
Yukon via CPU 4. CPU 19 gives 60.06 ms with that method.

For the headline estimate, I pooled all 18 master checks per core,
including the 12 from the preceding comparison below. No observations
were removed. I multiplied [the 61.964633 ms Yukon reference](../../packed674/unified/Release1053.md)
by the current candidate median divided by the pooled master median
(49.486 ms on CPU 4 and 76.581 ms on CPU 19). Using only the preceding
12 controls gives 60.48 and 60.37 ms. The older
[private calibration](Release76.md#yukon-projections) gives 74.35 and
74.86 ms. Hardware, proof and reference differences make these projections
uncertain. They are estimates from one signed stream.

The repeated local CPU 4 profile took 45.32 ms over 45 checks, down
from 45.80 ms. A second 30-check profile took 44.63 ms. The high-table
loop fell from 0.82 to 0.47 samples per check and the rectangle loop
from 0.67 to 0.27. The dot loop rose from 11.49 to 12.40. These sample
counts fluctuate between runs.

### Sharing sponge and bit-plane products

[The sponge](Sponge76.lean) pairs each column weight with both possible
top bits once per twist. This takes 24 products. Each of the 2,304 high
weights then needs one product with the polynomial coefficient. Over
four twists this saves 9,120 products. The new lookup is total beyond
the cache bounds. [The proof](Sponge76Route.lean) covers arbitrary
indices, including those outside the table.

The first version compiled through Solution and passed Gate but took
59.52 ms over 45 repeated checks. The generated C placed the 24-entry
cache constructor inside each lookup. The sampler attributed 8.82
samples per check to the constructor's inner function. I discarded
that version. Passing the completed cache into a separate consumer
also fixed the same problem in the existing 16-word input groups.
In the corrected C, `highTable` constructs the cache before calling
`fillHigh` and `groups` constructs both digit tables before calling
`fillGroups`. Neither lookup closure constructs a table.

[The bit-plane projection](Projection76.lean) prepares 32 source page
weights per plane and 33 destination page weights per twist. The low
digit split stays unchanged. Two 32-term dot products and two field
multiplications replace 96 individual multiplications per plane and
twist. [The equivalence proof](ReaderLog76.lean) reduces this to the
existing rectangle sum. The scalar projection still handles variable
length spans separately.


## Prior result before table sharing

The preceding build passed the **16 s startup limit locally** in all 12
fresh-process acceptance runs with logged startup. The slowest took
13.077 s. The separate 64 ms check limit is still at risk. Pooling
12 first checks per build and core projects to **63.91 ms via CPU 4**
and **62.50 ms via CPU 19** on Yukon. The implied additional reduction
for a 55 ms target is 13.9% and 12.0% respectively. These estimates
are sensitive to slow runs. The older [private calibration](Release76.md#yukon-projections) would give
78.6 and 77.5 ms using the 62.139 ms reference.

The final signed fixture still has 34,253 proof bytes and 998 trace
entries. The quick package check and standalone Gate passed. The clean
certificate and official Yukon timings remain unverified.

## Dispatch and coefficient sharing

Startup sampling on the earlier lane build found about 1,622 of 9,768
samples in the old terminal matrix initializer. This inclusive count
includes its callees. The [dispatcher](Dispatch76.lean) handles all B
proofs before falling through to the older verifier. The older verifier
tested for B again, which made the badge initialize a second terminal
matrix. The new fallback selects the joint or ordinary verifier directly.
The theorem `dispatch_eq` proves equality of oracle programs for every
key, statement, proof, schedule and reader. [The acceptance proof](Legacy76.lean)
uses that equality for legacy children. Witness sending is unchanged.

Gate output shrank from 1,286,776 lines of C to 914,822 with this change.
The previous terminal cache no longer appears in the generated verifier.
Startup sampling including one check fell from 10,310 to 7,030 samples.
The fresh-process measurements below use a separate warm-up.

The [coefficient evaluator](DynamicMatrix76Fast.lean) now builds the
normalized vanishing values once per first-level position. It constructs
the second-level table by extending each smaller table with a scaled
copy. For each of 20 positions, 511 field products build all 512 low
coefficients. The previous loop evaluated nine factors for each entry.
The six high terms reuse the first six low coefficients. `fastValues_eq`
proves equality of every coefficient and route offset on arbitrary
digest arrays. The evaluator preserves dynamic positions, transcript
binding, the matrix fallback and the final protocol.

### Fresh checks on the matched AVX2 fixtures

| Build | Core | Three checks in ms | Median ms | Startup range in s | Yukon projection |
|---|---:|---|---:|---:|---:|
| Dispatch only | 4 | 53.337, 52.860, 51.449 | 52.860 | 8.051–8.886 | 66.36 ms |
| Master | 4 | 48.017, 49.359, 49.543 | 49.359 | 7.728–8.099 | reference |
| Dispatch and coefficients | 4 | 81.659, 51.507, 49.020 | 51.507 | 8.150–8.311 | 64.66 ms |
| Master repeat | 4 | 51.778, 52.585, 56.574 | 52.585 | 7.790–8.733 | reference |
| Candidate repeat | 4 | 50.967, 80.710, 49.814 | 50.967 | 8.246–8.370 | 60.06 ms |
| Dispatch only | 19 | 79.123, 79.207, 79.273 | 79.207 | 11.978–12.416 | 64.16 ms |
| Master | 19 | 76.502, 76.133, 76.734 | 76.502 | 12.547–12.651 | reference |
| Dispatch and coefficients | 19 | 79.418, 131.371, 120.510 | 120.510 | 12.277–13.077 | 97.61 ms |
| Master repeat | 19 | 146.921, 76.110, 122.894 | 122.894 | 12.220–12.529 | reference |
| Candidate repeat | 19 | 77.017, 75.618, 76.350 | 76.350 | 12.140–12.436 | 38.50 ms |

Each estimate uses [master's 61.964633 ms Yukon median](../../packed674/unified/Release1053.md)
times the same-core candidate/master ratio. The first comparison measured
the candidate before master. The repeat reversed build and core order.
These runs reuse one signed proof per build. They measure process
variation on this machine and cannot establish the official timing or
variation across random draws.

### Alternating fresh processes and scheduling

Two additional local trials alternated builds on each core. Every
process checked the warm-up and one signed proof. Each trial used
candidate, master, master, candidate, candidate, master in that order.
The [diagnostic](reader_schedule76.py) reads Linux scheduler counters
in the parent, outside the harness timing interval. The first trial
sampled only the main thread, which waits while a worker verifies.
Only the second trial has valid scheduling data. Both have valid wall
times. All the wall times below include the file read and parse.

| Trial | Core | Build | Wall times in ms | Median ms |
|---|---:|---|---|---:|
| 1 | 4 | Candidate | 48.376, 99.715, 93.995 | 93.995 |
| 1 | 4 | Master | 47.387, 48.793, 49.428 | 48.793 |
| 1 | 19 | Candidate | 76.660, 125.993, 76.758 | 76.758 |
| 1 | 19 | Master | 76.486, 75.880, 75.825 | 75.880 |
| 2 | 4 | Candidate | 50.270, 48.572, 48.121 | 48.572 |
| 2 | 4 | Master | 48.797, 48.308, 47.373 | 48.308 |
| 2 | 19 | Candidate | 77.302, 76.390, 105.857 | 77.302 |
| 2 | 19 | Master | 86.091, 76.660, 76.317 | 76.660 |

The 105.857 ms candidate check on CPU 19 spent 105.450 ms scheduled
and 0.447 ms waiting to run. Waiting for the CPU does not explain that
sample. No scheduler data was collected on the original 120–131 ms
checks. There is no basis to discard those readings.

| Core | Candidate median of 12 | Master median of 12 | Projected Yukon |
|---|---:|---:|---:|
| 4 | 50.619 ms | 49.078 ms | 63.91 ms |
| 19 | 77.160 ms | 76.494 ms | 62.50 ms |

These medians pool all first checks of the preceding build and corresponding
master controls, without removing slow samples. The official rule uses
only three fresh processes. On CPU 19, slow checks affected the candidate
in the first run and master in the repeat. This accounts for the large
difference between those two projections.

## Why the first version was slow

The public layout places 199,275 typed words in 28 spans. Its reference
reader emits two terms per word, followed by 16,384 plane terms and
the link terms. Four separate passes compute the weighted sum for four
field twists. Each pass maps physical addresses into the compact stack,
looks up the weights and multiplies them. Master uses a different layout
and factors most of that computation before doing the field products.

On CPU 4 the original public reader spent about 119 samples per check
in the bank lookup and 55 in the aggregate loop alone. The plane
constructor took another 20. The field dot product loop accounted for
about 81 samples per check on the candidate and 5.5 on master. These
are exclusive instruction samples at a nominal 1 ms interval. In
particular, the dot product routine serves several callers.

## Changes

- [Projection76](Projection76.lean) checks that each span maps to
  consecutive compact words. It splits the source into digit and page
  weights. All full pages share two digit sums, split at the destination
  page boundary. Only the leading and trailing fragments require direct
  evaluation. Bit planes use the same factorization with 512 limbs per
  page. Other input shapes retain the reference implementation.
  [ReaderLog76](ReaderLog76.lean) proves equality to the original linear
  form, including repeated addresses and both endpoints of partial pages.
- [Sponge76](Sponge76.lean) selects the endpoint before entering the
  lane loop. This computes the previous-output and message weights once
  per bottom endpoint. An earlier attempt to pass conditional functions
  into the loop still placed their construction inside the generated
  per-lane closures. The first optimization shared a dot product
  prefix across the 256-word and 183-word signature input fragments.
  The current version handles the first 10 and last 7 words directly.
  It factors the other 432 words into 27 groups of 16. The destination
  offset splits each group at the same digit. Two shared digit sums and
  two 27-term page sums account for all carries. Including the two ends,
  this needs 87 gather products per lane. [Sponge76Carry](Sponge76Carry.lean)
  proves the identity for every one of the 17 lanes.
- [DynamicMatrix76Fast](DynamicMatrix76Fast.lean) folds the pattern
  arrays directly. Of 515,977 taps, 258,607 have unit coefficient and
  220,528 use the second basis vector. The reader scales the low table
  once for the second case. It retains general multiplication for every
  other coefficient. The current reader shares all three
  weight tables between static and dynamic terms. It processes the
  32,812 dynamic patches directly in array order, accumulating consecutive
  terms with the same high coordinates and selector before multiplying
  by the common weight. A change of coordinates flushes the partial sum.
  The proof works for arbitrary patch order.
- [Projection76](Projection76.lean) uses precomputed gathers for partial
  spans and bit planes. The link bank reuses the same twisted view as
  the rest of the projection. The slow path remains available if the
  point lengths or span-contiguity checks fail.
- [Sponge76](Sponge76.lean) builds the two high-coordinate lookup
  tables before filling 2,304 entries. The generated code previously
  called both constructors inside that loop. [The combined projection](Projection76.lean)
  also builds one view per twist for both sets of terms. The proof uses
  linearity of the four-term sum.

## Profiling passes on CPU 4

| Variant | Checks after first | Median ms | Dot loop samples/check | Equality kernel samples/check |
|---|---:|---:|---:|---:|
| Master 17/11/9 | 150 | 47.31 | 5.46 | 1.77 |
| Original public | 20 | 492.43 | 80.90 | 23.45 |
| Tiled projection | 45 | 185.80 | 82.38 | 13.02 |
| Array scans and conditional closures | 45 | 182.51 | 81.51 | 13.56 |
| Explicit endpoint branch, fast products and link tables | 45 | 144.83 | 44.69 | 13.76 |
| Overlapping fragments and basis cache | 45 | 120.17 | 34.64 | 13.02 |
| Shared view and hoisted high tables | 45 | 101.35 | 35.18 | 3.38 |
| Grouped inputs, gathers and matrix patches | 45 | 88.46 | 31.09 | 3.07 |
| Same build, separate profile | 30 | 83.66 | 31.17 | 3.40 |
| Two message windows and paired state weights | 45 | 75.06 | 14.13 | 3.36 |
| Shared windows, encoded taps and grouped selectors | 45 | 54.87 | 13.84 | 3.29 |
| Factored planes and packed links | 45 | 51.07 | 12.29 | 2.84 |
| Streamed setup and previous-output recurrence | 45 | 52.44 | 12.40 | 2.87 |
| Combined taps and sparse Y table | 45 | 52.12 | 12.11 | 1.76 |
| Paired taps and scalar coefficients | 45 | 49.55 | 12.13 | 1.73 |
| Nine-product gather (discarded) | 45 | 51.32 | 13.76 | 1.84 |
| One reduction per lane | 45 | 47.76 | 11.40 | 1.84 |

These sampled runs repeat an accepted proof in one process. They diagnose
where CPU time goes. Compilation on other cores overlapped some intermediate
passes. Small differences between passes are sensitive to load. Reproduce
using [profile76.py](profile76.py) with the loader, verifier executable
and matched step-16 directory. Set PROFILE_RUNS to the desired repeat count.

## Isolated first checks

[reader_bench76.py](reader_bench76.py) pins one Lean thread via the
environment. The caller pins the process to one CPU with taskset. Each
process checks a warm-up file before the signed proof. All three processes
must accept. The last process also checks eight negative cases. The
experiments use extended diagnostic timeouts, including for startup.

| Build | Core | First checks in ms | Median ms | Startup range in s |
|---|---:|---|---:|---:|
| Master | 4 | 51.032, 47.442, 47.624 | 47.624 | 7.767–7.968 |
| Original public | 4 | 557.674, 570.897, 513.985 | 557.674 | 11.986–12.616 |
| Before view sharing | 4 | 119.613, 129.557, 118.605 | 119.613 | 11.829–13.159 |
| Shared view | 4 | 100.169, 102.127, 108.149 | 102.127 | 12.308–12.466 |
| Master | 19 | 75.363, 75.869, 76.037 | 75.869 | 12.030–12.157 |
| Original public | 19 | 841.906, 789.484, 788.851 | 789.484 | 18.344–18.454 |
| Before view sharing | 19 | 185.133, 188.665, 188.165 | 188.165 | 18.557–18.651 |
| Shared view | 19 | 163.429, 163.656, 168.158 | 163.656 | 18.630–19.328 |
| Master repeat | 4 | 84.687, 48.396, 51.175 | 51.175 | 7.831–8.243 |
| Grouped public | 4 | 85.939, 83.945, 83.551 | 83.945 | 11.706–12.248 |
| Master repeat | 19 | 77.833, 77.489, 94.756 | 77.833 | 11.525–11.878 |
| Grouped public | 19 | 131.591, 131.867, 146.173 | 131.867 | 17.086–17.530 |
| Two message windows and paired state weights | 4 | 74.240, 76.802, 82.351 | 76.802 | 12.425–14.435 |
| Two message windows and paired state weights | 19 | 123.260, 122.966, 123.334 | 123.260 | 18.888–19.489 |
| Shared windows, encoded taps and grouped selectors | 4 | 59.233, 56.926, 59.740 | 59.233 | 11.820–11.948 |
| Shared windows, encoded taps and grouped selectors | 19 | 91.887, 92.393, 92.072 | 92.072 | 18.179–18.254 |
| Master control 12 | 4 | 55.195, 48.634, 50.334 | 50.334 | 8.252–8.637 |
| Factored planes and packed links | 4 | 55.562, 55.105, 56.375 | 55.562 | 13.160–13.889 |
| Master control 12 | 19 | 77.217, 75.567, 76.972 | 76.972 | 12.435–12.698 |
| Factored planes and packed links | 19 | 87.141, 85.091, 85.653 | 85.653 | 19.592–20.430 |
| Master control 13 | 4 | 49.298, 48.693, 52.366 | 49.298 | 7.959–8.303 |
| Streamed setup and previous-output recurrence | 4 | 58.766, 55.008, 55.722 | 55.722 | 11.884–13.150 |
| Master control 13 | 19 | 77.276, 135.057, 77.839 | 77.839 | 12.151–12.330 |
| Streamed setup and previous-output recurrence | 19 | 84.461, 138.117, 84.024 | 84.461 | 17.625–18.250 |
| Combined taps and sparse Y table | 4 | 51.238, 54.001, 52.901 | 52.901 | 11.484–11.903 |
| Combined taps and sparse Y table | 19 | 82.861, 84.154, 97.127 | 84.154 | 17.776–18.158 |
| Master control 15 | 4 | 49.309, 47.170, 47.722 | 47.722 | 7.969–8.125 |
| Paired taps and scalar coefficients | 4 | 53.521, 51.548, 49.796 | 51.548 | 12.256–12.762 |
| Master control 15 | 19 | 76.518, 75.719, 75.750 | 75.750 | 12.546–12.692 |
| Paired taps and scalar coefficients | 19 | 80.522, 80.368, 80.289 | 80.368 | 19.641–19.909 |
| Master control 16 | 4 | 47.795, 47.218, 51.525 | 47.795 | 7.709–8.216 |
| Nine-product gather (discarded) | 4 | 51.094, 50.558, 52.736 | 51.094 | 11.937–11.986 |
| Master control 16 | 19 | 76.602, 77.932, 76.049 | 76.602 | 12.302–12.398 |
| Nine-product gather (discarded) | 19 | 161.168, 85.335, 85.682 | 85.682 | 18.012–18.442 |
| Master control 17 | 4 | 49.258, 47.590, 46.840 | 47.590 | 7.568–7.602 |
| One reduction per lane | 4 | 47.395, 48.517, 47.908 | 47.908 | 11.472–11.720 |
| Master control 17 | 19 | 137.110, 76.090, 77.063 | 77.063 | 11.803–11.987 |
| One reduction per lane | 19 | 77.705, 78.232, 77.667 | 77.705 | 17.381–17.691 |

## Earlier Yukon estimates before dispatch specialization

The estimate multiplies [master's recorded 61.964633 ms](../../packed674/unified/Release1053.md)
by the candidate/master median ratio on each core using the last master
control in the table. The local measurements
use matched statements and the same public key. The historical Yukon run
used another draw. The local ratios can vary with CPU load, and the two
cores do not establish an uncertainty interval.

| Candidate | CPU 4 ratio | CPU 19 ratio | Yukon via CPU 4 | Yukon via CPU 19 |
|---|---:|---:|---:|---:|
| Shared windows, encoded taps and grouped selectors | 1.245 | 1.195 | 77.12 ms | 74.03 ms |
| Factored planes and packed links | 1.168 | 1.111 | 72.35 ms | 68.87 ms |
| Streamed setup and previous-output recurrence | 1.171 | 1.096 | 72.55 ms | 67.91 ms |
| Combined taps and sparse Y table | 1.112 | 1.092 | 68.88 ms | 67.67 ms |
| Paired taps and scalar coefficients | 1.083 | 1.043 | 67.12 ms | 64.62 ms |
| Nine-product gather (discarded) | 1.074 | 1.112 | 66.53 ms | 68.90 ms |
| One reduction per lane | 1.007 | 1.008 | 62.38 ms | 62.48 ms |


### Sensitivity to calibration

Each row holds the first lane run fixed and uses each of the five master
controls from runs 12 through 17 as a denominator. The range describes calibration
variation on this fixture. It excludes variation across draws, changes
in compiler output and architectural differences.

| Core | Master median of medians | Projected range | Central estimate | Local median needed for 55 ms | Further reduction |
|---|---:|---:|---:|---:|---:|
| 4 | 47.795 ms | 58.98–62.38 ms | 62.11 ms | 42.42 ms | 11.4% |
| 19 | 76.972 ms | 61.86–63.56 ms | 62.55 ms | 68.32 ms | 12.1% |

The older [private verifier calibration](Release76.md#yukon-projections)
gives 74.4 and 78.1 ms using its 62.139 ms reference. The matched master
control better reflects the current local environment, but the disagreement
is another reason to require an actual Yukon run. The published master
results omit badge startup, so the verification ratio cannot establish
whether startup fits 16 seconds. Startup runs through the warm-up reply.
The 64 ms cap applies to the median of three checks, one per process.

### Earlier repeat with the same executable

After the startup experiment I repeated master and the retained lane
executable on the same saved proofs.

| Build | Core | First checks in ms | Median ms | Startup range in s |
|---|---:|---|---:|---:|
| Master | 4 | 49.697, 49.542, 48.083 | 49.542 | 8.229–8.865 |
| Streaming marks (discarded) | 4 | 51.265, 48.872, 52.973 | 51.265 | 11.767–12.424 |
| One reduction per lane | 4 | 48.433, 47.953, 51.706 | 48.433 | 12.614–12.741 |
| Master | 19 | 77.949, 76.060, 76.978 | 76.978 | 12.687–13.089 |
| Streaming marks (discarded) | 19 | 81.719, 82.834, 78.576 | 81.719 | 19.174–19.667 |
| One reduction per lane | 19 | 78.733, 78.160, 78.804 | 78.733 | 18.878–19.240 |

The repeat projects to 60.58 ms via CPU 4 and 63.38 ms via CPU 19. Keeping
the repeat fixed and using the fastest earlier CPU 19 master median
instead gives 64.40 ms. The timing margin is too narrow to claim
a reliable pass. CPU 19 also exceeded the local badge startup limit
in every trial of the retained build.

## Factoring the sponge and projection

There are 32 endpoint pairs per twist and four twists. The following intermediate counts sum
the lengths of the gather calls in one `Sponge.part`. They exclude table
preparation, the products used to combine sums and the separate scalar
and plane projections.

| Component | Before | After | New gather lengths |
|---|---:|---:|---|
| State | 3,262 | 1,375 | 275 segments × 5 |
| Previous | 706 | 461 | 245 + 10 + 31 + 25 × 7 |
| Message | 4,669 | 877 | 18 × 8 + 18 × 16 + 17 × 16 + 14 × 10 + 3 × 11 |
| Input | 1,479 | 1,479 | 17 × 87 |
| Total | 10,116 | 4,192 | 536,576 across all 128 pairs and twists |

- [State](Sponge76Rows.lean) pairs the even and odd pages. Each pair
  shares the column and polynomial factor. The fifth weight includes
  the contribution of the repeated final word. The 256-digit dot product
  is evaluated by the existing eight-coordinate `digitPair` identity.
- [Previous outputs](Sponge76Carry.lean) reuse the first 245 products
  for both a partial row and the first 245 positions of a full row.
- [Message](Sponge76Message.lean) uses two four-bit windows. The stride
  is 17, so advancing one word increments the low digit by one modulo
  16. The offset 234 contributes 10 in the first window and 14 in the
  second. There are three possible carries. The last row has either
  10 or 11 surplus words, removed with a separate sum.
- The initial window version spent 8.22 samples per check preparing
  factors. Inspection of Gate's C output showed both constructors inside
  the lookup closures. The revised [consumers](Sponge76.lean) accept
  already constructed windows. Both calls to `windows16` now occur once
  in `message`. The padding weight is also shared across twists.
- [Matrix](DynamicMatrix76Fast.lean) accumulates three selector coefficients
  per run of equal high x coordinates. The current 34,442 fixed groups
  have 2,800 runs. A coordinate change flushes the quadratic polynomial
  evaluated by Horner's rule. The proof covers arbitrary group order.
  Lookup codes for common taps are computed at setup. A field in the
  [template](DynamicMatrix76.lean) proves that the codes equal the map
  of the encoder over the original patterns. General taps still read
  their original coefficient and position.
- [Bit planes](Projection76.lean) start at an eight-word boundary.
  Factoring the three common low bits reduces each digit dot from 512
  to 64 products. [The proof](ReaderLog76.lean) expands each contracted
  term into eight original summands.
- The link evaluation packs each group of four terms as an address
  and weight, sharing the two limb factors. The last eight terms are
  evaluated unchanged. A direct evaluation handles page crossings.


## Startup and the previous-output recurrence

The [startup cache](DynamicMatrix76Cache.lean) inserts the fixed patterns
directly into row buckets in reverse traversal order, avoiding a temporary
list of over 1.6 million entries. It filters and converts each selected
row in one pass. [The symbolic comparison](DynamicMatrix76Symbolic.lean)
sends each term through all three substitution plans in sequence, retaining
only the final list. Identical forms can be accepted by equality. Other
forms still use the checked sort and cancellation algorithm.

The previous-output sum uses the established eight-coordinate carry
recurrence for the 255 adjacent products. Subtracting the final ten terms
recovers the 245-product prefix. This removes another 245 gather products
per pair and twist, at the cost of the recurrence. Only the 250 high
weights used for previous outputs are prepared for those reads.

The local profiler supports `PROFILE_STARTUP=1` to print the samples before
the second check separately. This diagnostic includes one accepted proof
in the setup sample and differs from the fresh-process warm-up method.

## Matrix lookup tables

The common tap codes share one 16,384-element array. The decoder now
checks a single bound before reading either common coefficient. The
remaining 36,842 taps use their original coefficient and position.

The 34,442 fixed groups read nine out of 32 blocks of high Y coordinates,
each of size 1,024. The [matrix evaluator](DynamicMatrix76Fast.lean)
splits the 15 coordinates into 10 low and five high bits. It computes
the 9,216 common products once. The cache has 18,432 slots, including
unused slots. Any other lookup, including dynamic offsets, uses the
same two factors directly. The equivalence proof uses the split of
the multilinear equality polynomial and holds for every index.

The initial cache returned a function directly. The generated C took
the lookup index as an extra argument and built the array per hot read.
The diagnostic run was interrupted before a median could be obtained.
The final version wraps the lookup in a structure. The Gate-generated C
calls the two-argument cache constructor before entering the two scans.

## Paired matrix taps

The [template encoder](DynamicMatrix76.lean) found 218,594 disjoint
adjacent pairs in which a unit tap is followed by the second basis
coefficient one Y row later. Their shared sums cost 8,064 extra table
entries and cut the scan from 515,977 to 297,383 codes. The proof
expands paired and single codes against the original ordered sum.
Of 36,842 general taps, 36,435 have zero imaginary coefficient and can
use a scalar product. Other coefficients use full multiplication.

## Discarded gather arithmetic experiment

An experimental inner loop splits the even and odd bit positions
twice. Nine ordinary integer products replace 16 in each low carryless
product. The proof uses polynomials modulo X⁶⁴ for the two splits. It
then proves equality of the accumulator to the original gather sum
including the large-array and out-of-bounds cases. The optimized loop
is local to the sponge and projection. It uses the original field
reduction, and changes no transcript operations.

The compiled loop used 54 integer products per gathered pair instead of
96. The 45-check median increased from 49.55 to 51.32 ms and a second
30-check profile went from 48.89 to 53.74 ms. CPU 19 also regressed on
fresh processes, despite a 0.45 ms improvement on CPU 4. I removed the
experiment from the candidate. The next revision starts from paired taps.

## One reduction per lane

The [lane accumulator](Sponge76.lean) transposes the 750 state
coefficients once per twist. Multiplying five page weights by each
segment weight in advance leaves one contiguous dot product per lane.
The bottom layer uses 25 terms per lane and the top uses 30. This keeps
the same number of gathered products, but reduces 275 accumulators per
endpoint pair to 50. It also replaces 275 multiplications by segment
weights with 55. [The proof](Sponge76Rows.lean) splits the longer sum
back into five-term blocks. The verifier uses the original field kernel.

The final state gathers are 25 lanes × (25 + 30) terms. The previous-output
recurrence reduces the 461 terms in the intermediate table to 216.
This leaves 3,947 gathered products per pair and twist, or 505,216 total.

A separate startup experiment streamed marks through substitution and
normalization as each chunk arrived. Its staged Lean build and Gate passed.
Its first-check medians were higher on both cores. Startup results varied
across repeats.
I restored the prior startup code.

## Verification scope

The latest build reused unchanged dependencies and rebuilt the changed
modules and their dependents through `Solution`. Gate passed with
120,862 constants in the theorem closure. Gate logs contain duplicate normalized-name
diagnostics from the Lean environment, also seen in the earlier builds.
Gate exited successfully. The checked projection, matrix and certificate
theorems depend only on propext, Classical.choice and Quot.sound.

The declared per-query error remains 2⁻¹²⁸, completeness error zero,
qV 16,384 and fuel 2⁴⁸ + 10,240 per word. The general fallback remains
available. Every fresh check accepted and every group of eight negative
cases was rejected. The quick source and assembly check passed. The linked
prover matched the AVX2 fixture producer byte for byte.

The clean local certificate remains provisional. Yukon timing is unverified.
The normal submission still selects master. The experimental release
archive SHA-256 is `918407fab4482e617914987aeea4d5c45283734010dcd0c142802f285d40edb6`.

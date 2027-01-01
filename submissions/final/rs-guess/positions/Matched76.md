# Matched AVX2 run of 14/11/9 against master

One local 16-step stream on an Intel i5-14500. The master control is the
17/11/9 entry at `ddd6380`. The candidate is the grouped public-position
build from `d28d61e` with the tail-recursive template traversal in
[DynamicMatrix76Clocks.lean](DynamicMatrix76Clocks.lean). The default
submission directory still selects master. This is a staged experiment.

## Measured prover results

| Quantity | Master | Public 14/11/9 |
|---|---:|---:|
| Final proof bytes | 39,719 | 34,253 |
| Signed file bytes | 177,057 | 157,155 |
| Signed trace queries | 1,117 | 998 |
| Timed step 16, s | 12.867 | 14.317 |
| Secure step 16, s | 19.212 | 19.978 |
| Timed stream, s | 848.562 | 850.012 |
| Secure stream, s | 825.930 | 826.697 |
| Local time × proof bytes | 33,704,045 | 29,115,446 |

The candidate saved 5,466 proof bytes (13.76%). Its terminal cost increased
by 1.449 s (11.26%). The product fell 13.61% because the common prefix
cost 835.695 s locally. The prefix scales differently on AVX-512, so this
percentage cannot be applied directly to a Yukon score. Grinding and path
sharing also vary between draws.

[The driver](signed_stream.py) used `MATCHED76=1`, eight threads on CPUs
0,2,4,6,8,10,12,13, a fresh signing service and fresh inputs. Both
[AVX2 builds](native76.sh) used x86-64-v3 with PCLMULQDQ. Master was
regenerated with the 11-column terminal from the master source, the
AVX2 adapter and the local Rust borrow correction. Intermediate assembly
and both setup tables matched byte for byte. The driver ran steps 1–15
once per mode. It passed the same 613,952-byte checkpoint and final leaf
to master and then the candidate. Each terminal signed its own child and
final proof. Secure replay reproduced every file, with 33 signatures,
33 replays, zero refusals and zero mismatches. Some compilation ran on
other cores during the shared prefix. This development driver uses relaxed
timeouts. It does not reproduce the official sandbox or two-machine run.

## Measured verifier results

Each [check](reader_bench76.py) used the corresponding Gate-generated
executable with one Lean thread, the ordinary 8 MiB stack and a warm-up
followed by a first check in each of three fresh processes. No compilers
ran during this series. All 12 checks accepted. Both verifiers rejected
all eight mutation tests on each core.

| Build | Core | Three checks in ms | Median ms | Warm-up range in s |
|---|---:|---|---:|---:|
| Master | 4 | 78.735, 50.980, 51.910 | 51.910 | 7.425–8.350 |
| Public | 4 | 539.752, 559.853, 541.092 | 541.092 | 11.668–11.800 |
| Master | 19 | 75.866, 75.961, 75.810 | 75.866 | 11.620–11.971 |
| Public | 19 | 805.987, 790.351, 801.750 | 801.750 | 17.992–18.148 |

The original public build overflowed the default stack before warm-up.
The replacement builds each template in reverse order using an accumulator,
then reverses it once. Lean proves the result equals the original traversal
for every accumulator. The core-19 startup times still exceed the 16 s
startup limit locally. The local checker allows extra time to collect data.

## Superseded Yukon projection

Use the [source-matched #1053 calibration](VerifierProfile76.md#current-result)
for current estimates. The older calculation below assumed master
and #1053 had the same runtime.

[The recorded Yukon median for #1053](../../packed674/unified/Release1053.md)
was 61.964633 ms on another draw. The local master includes later verifier changes. Multiplying it by each pair's local
public/master median ratio gives 645.9 ms on the core-4 comparison and
654.8 ms on the core-19 comparison. Meeting 64 ms would require about
a 10.1–10.2× speedup under this model. Applying the older
[private calibration](Release76.md) directly instead gives 804–840 ms.
These are sensitivity estimates. No public-position verifier was timed
on Yukon in this experiment.

## Candidate artifact

[The release script](release_public76.sh) produced 1,024 Lean files
(33,344,013 bytes) and six assembly files (162,803,124 bytes). The
source rule reported zero findings and the quick check linked a binary
identical to the one timed here. The separate incremental Gate check
reported 119,336 constants with only propext, Classical.choice and
Quot.sound. The staged archive SHA-256 is
`ef8d4c5d87fa9c6546dcb8b85e0c44d2c161f1b8d2ca4cee0936097f81ee020e`.

## Clean certificate result

**Rejected at the build limit.** A fresh `rf-cert final` on the same staged
files ran out of its 1,200 s build window. It wrote 812 submission
`.olean` files plus the rendered challenge. Of 212 outstanding submission
modules, 163 belonged to the radius proofs. The build log had no Lean
error before timeout. The harness did not run the comparator, kernel
replay, Gate or badge phase for this attempt.

For diagnosis, a separate four-worker build used the clean run's 812
completed modules and compiled the remaining 212, including Solution,
in 323.013 s of additional wall time (1,202.462 CPU seconds). Its
standalone Gate check passed. Both RFBadgeLink.lean and RFBadgeVerify.c
were byte-identical to the files used for the verifier measurements.
The local Nix Lake wrapper uses two workers. The continuation used a
different level of parallelism, so adding its wall time to the timeout
would understate the likely two-worker cost. These checks do not establish
a competition certificate.

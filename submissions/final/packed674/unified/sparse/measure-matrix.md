# Timing the terminal typed matrix

This diagnostic calls the compiled `Matrix.Cache.direct` export used in
`Grid.wireDirect`. It links a copy of the clean gate object with a small C
driver and the original Lean imports. It leaves the badge and certificate
unchanged. The driver requires `liveOk` and compares both output limbs of
every call with the gate's `Matrix.Cache.oneLookup` result.

The input is the [40,492-byte offline fixture](Transport.md) produced from
the signed five-step intermediate proof. The earlier 17/12/10 verifier
accepted its exact trace. Candidate 30 uses 17/12/9 openings downstream
of the same typed front. The driver checks the query lengths and chaining
through the typed segment and reads its 20 row challenges, batching scalar
and 21 column challenges at zero-based trace indices 154–173, 174 and
175–195 respectively. The gate's `fe2At` decodes the first 16 answer bytes.

Run in the Nix development shell with an otherwise idle core and a fresh
output directory. The last argument selects the core.

```bash
u=.lake/674work/unified
sp=submissions/final/packed674/unified/sparse
badge=$u/cert-unified/logs/cert/run.jXBKujv3/work/tree/badge
bash "$sp/measure-matrix.sh" "$badge" "$u/sparse-live/terminal.trace" "$u/matrix-bench" 13
```

The harness records elapsed and thread CPU nanoseconds in `samples.txt`.
The interval includes the matrix call only. Initialization, parsing, point
construction, the reference calculation and result checks are outside it.
Repeated evaluations reuse one point and the initialized cache. These
measurements cannot be substituted for a three-process badge measurement.

On candidate 30, pinned to CPU 13 at nice level 10, all 31 calls matched
the reference limbs `5b25edd6a96af367` and `a8ef45457f052e39`.

| Clock | First call | Median of next 30 | Range of next 30 |
| --- | ---: | ---: | ---: |
| Elapsed | 6.190120 ms | 5.976973 ms | 5.856287–6.097441 ms |
| Thread CPU | 6.170428 ms | 5.958343 ms | 5.837382–6.078917 ms |

The gate object SHA-256 is
`5e0f9f72213b56b41c8b4ff65e31bdbfb8a23d4f131de991ef1779cc565ed1ee`.
The fixture trace SHA-256 is
`18fa8779536ebd222358e2017ecfed4596152f15d0f2a3cf3e72f1a07259ed75`.

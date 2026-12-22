# Packed BEEP for #674

**Pack coefficients before encoding.** The previous 512 B estimate for random L0 assumed 64 separately encoded polynomials. Pair the GF(2³²) coefficients across one lane bit into GF(2⁶⁴). Now 32 polynomials of length 32,768 evaluated at random GF(2⁶⁴) points cost 256 B per row. The total is still 2²¹ original symbols. Folding five lane bits leaves 32,768 entries, exactly the input to the previous L1. The inner proofs stay as in [#674](README.md).

| Level | K | Random domain | Rate | Row | Folds | Queries | Grind bits |
|---|---:|---:|---:|---:|---:|---:|---:|
| L0 | 32,768 | 2²² | 1/128 | 256 B | 5 | 22 | 20 |
| L1 | 2,048 | 2²² | 1/2048 | 256 B | 4 | 14 | 19 |
| L2 | 128 | 2²¹ | 1/16384 | 256 B | 4 | 10 | 21 |

All siblings use 32 B. The [screen](packing.py) reprices the L0 bands with degree 32,773, retained count 2¹⁹, p = 8, loss 44/1000 and list cap 2⁶⁵. The band minimum is 126,012 and the position ceiling is 131,052 with six degree increments and the same assumed 14 late points. Use 128,000. The script checks selected numerical inequalities, not the full Lean argument.

## Connecting to the original linear claims

Write σ(x) = x^(2³²) on GF(2¹²⁸). Take β in GF(2⁶⁴) outside GF(2³²), and z = a + βb for two subfield coefficients. For weights u,v in GF(2¹²⁸), let t = (v + βu)/(β + σ(β)). In characteristic two,

    Σ(ua + vb) = Σ((u + t)z) + σ(Σ(σ⁻¹(t)z)).

Indeed z + σ(z) = (β + σ(β))b. Here σ⁻¹ is 96 squarings. For a known aggregate claim one can send the right inner sum as one 16 B value and infer the left sum. Bind both before randomly batching them. The [field check](bridge.rs) passed 128 independent test vectors with 256 pairs apiece. It checks the algebra only. The verifier still needs efficient weight evaluation, valid GF(2⁶⁴) coefficients for extracted words, correct ordering with the existing Frobenius claims and an error budget for batching. This formula applies to linear claims after the circuit reduction.

## Tradeoff

The fixed charge keeps #674’s 9,638 B, adds 592 B twice for L1/L2 and 768 B for L0 (6 initial + 4 fresh + 40 advice − 2 old evaluations, all 16 B). All 46 rows are charged in full. Additional bridge, framing and transition bytes are excluded and stress-tested separately.

| Passing draws | Median B | p95 B | Beat 48,786 B with 512 B extra | Secure sensitivity |
|---|---:|---:|---:|---:|
| 1/1/1 | 48,294 | 48,710 | 47.0% | 13.28 s |
| 2/3/1 | 48,070 | 48,422 | 81.9% | 13.51 s |
| **4/3/1** | **47,974** | **48,326** | **92.3%** | **13.75 s** |
| 8/4/2 | 47,782 | 48,102 | 99.5% | 14.35 s |

Start at 4/3/1. This leaves 459 B of extra space at the modeled 95th percentile and saves 286 B at the median relative to the [previous 8/4/2 hybrid](FRONTIER.md). The more aggressive packed 8/4/2 has 683 B of space at p95.

[Measured encoding](packed.csv) on eight local CPUs took 2.311 s median including local point generation and excluding the packing pass, hashing and verifier work. The separate 16-lane K = 65,536 experiment took 3.274 s and changes downstream dimensions. For the recommended shape the service model saves 5.305 s gross on L0 and adds 0.048 s for coordinate queries. At half credit the earlier 13.103 s becomes 12.809 s before search. Adding 0.936 s of modeled p95 search yields 13.745 s. At 1.5× all three new encoder and coordinate costs this rises to about 15.86 s. The timed stream estimate before search and savings is 24.327 + 1.799 + 2.311 = 28.437 s. These are sensitivities using local rates and historical Yukon data. Secure replay, actual wire size, verifier time and certification are unmeasured.

Run python3 docs/competitor-record/packing.py from the repository root in the Nix shell. For the Rust checks use the [baseline build instructions](README.md) with packed.rs and bridge.rs copied to the examples directory and their respective example names.

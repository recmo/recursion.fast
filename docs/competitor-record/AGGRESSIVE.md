# A 45.7 kB target from #674

Keep ArthurOstapenko’s [#674 inner hierarchy](README.md). Change the terminal proof to four-way packing, three different domain lengths and a fixed nonce search range at each opening. The [Yukon endpoint](https://api.yukon.org/api/benchmarks/890ac3a9-1aea-4ee5-9320-987aaa7072e3/submissions) is still 48,786 B at 14.811 s. This proposal targets the smallest size. The original first 15 steps alone took 18.970 s.

| Level | Message length | Random points | Rate | Folds | Queries | Sibling widths from root | Local encoding median |
|---|---:|---:|---:|---:|---:|---|---:|
| L0 | 32,768 | 5,242,880 | 1/160 | 4 | 21 | 17×31, 3×30, 3×29 | 2.804 s |
| L1 | 2,048 | 3,145,728 | 1/1536 | 4 | 14 | 19×31, 3×30 | 0.852 s |
| L2 | 128 | 2,359,296 | 1/18432 | 4 | 10 | 20×31, 2×30 | 0.355 s |

Widths are in bytes for the deepest path. Use a complete binary tree, splitting the leftmost leaves of the preceding full tree to accommodate the extra points. Short paths stop one depth earlier. For position draws map a 40-bit integer x to floor(x · n / 2⁴⁰). The model simulates uniform positions and charges the maximum rounding bias in the position inequality. The first draw can provide four positions alongside a 64-bit nonce threshold, then six per continuation. The revised sampler and tree need a proof.

## Fields

The proposed L0 takes four GF(2³²) coefficients across two lane bits into one GF(2¹²⁸) coefficient. Each row has 16 such lanes. **Keep the evaluation points in GF(2⁶⁴)** so the identical 32-column encoder can evaluate the low and high halves separately. All three rows are 256 B before terminal reconstruction. The [Rust check](four.rs) verified the 16 dual-basis pairings, 128 linear openings of 256 packed entries each and 128 split Horner evaluations in the actual field implementation.

Let σ be the 2³²-power Frobenius, bᵢ a basis over GF(2³²) and dᵢ its trace dual. For z = Σᵢ aᵢbᵢ, recover aᵢ = Tr(dᵢz). An aggregate linear claim with weights wᵢⱼ is

    Σᵢⱼ wᵢⱼ aᵢⱼ = Σₖ σᵏ(Σⱼ zⱼ Σᵢ dᵢ σ⁻ᵏ(wᵢⱼ)),   k = 0,1,2,3.

Send three inner sums, infer the fourth from the known aggregate, bind them and batch. This assumes one aggregate before the conversion. Every additional independent conversion adds 48 B. The [two-way design](PACKING.md) used 16 B and five folds. Four-way packing saves 176 B of BEEP data and costs 32 B more for the bridge, a net **144 B**. No credit is taken for the original fold messages disappearing.

The [field screen](fields.py) checks the checkout’s [mass witnesses](../../submissions/final/lean/Solution.lean#L443-L458). Replacing 64-bit points by 32-bit points fails all 29/44/70 trial inequalities even using only a lower bound on mass. Fresh witnesses could change that result. At the same six probes and list limits, the [seed mass](../../submissions/final/lean/BalancedProof4.lean#L185-L191) exceeds its reserve with 64-bit challenges by 114–120 bits. At 128 bits all three numerical checks pass with 7.7–14.2 bits to spare. The 96-bit calculation is only a field-size sensitivity since GF(2⁹⁶) cannot contain GF(2⁶⁴). Using GF(2²⁵⁶) throughout the later levels would double each extension lane at unchanged geometry. Four-way packing lets the L0 extractor work directly with the entire extension field.

## Search and time budget

Try each prescribed range in order and choose the passing nonce with the fewest encoded sibling bytes, breaking ties by nonce. If none pass, continue to the first success. Bind the transcript before each search so each trial hashes 40 bytes. [30,000 simulated streams](aggressive.py) resample a seeded empirical distribution of 30,000 path sets per geometry. The figures include the 48-byte bridge and assume #674’s 16-byte L2 lane recovery. Losing that recovery adds 160 B. The fixed budget is 9,638 + 3 × 592 + 48 + 35 × 256 + 10 × 240 = 22,822 B before siblings.

| Search range in millions, L0/L1/L2 | Median B | p95 B | Below 46,000 B | Secure time sensitivity |
|---|---:|---:|---:|---:|
| Power-of-two domains 2²²/2²²/2²¹, 22/14/10 queries, 16/10/14 | 46,008 | 46,287 | 27% | 14.19 s |
| Proposed domains, 14/10/6 | 45,802 | 46,175 | 80% | 14.04 s |
| Proposed domains, 16/12/8 | **45,737** | **46,102** | **88%** | **14.30 s** |

The 16/12/8 case leaves 2,683 B for further changes at p95 while beating the record. Only 262 B remain at the median to stay below 46,000. The 14/10/6 case saves 0.26 s for 65 B and is the first implementation choice.

The [three-trial measurements](sweep.csv) cover the multipoint encoder and local point generation on eight CPUs. All levels used the level-zero domain generator as a throughput proxy. They exclude real packing, Merkle construction, replay and bridge work. Adding coordinate service cost gives 4.133 s. The [service model](model.py) prices the reduction in tree work at 10.184 s. Crediting half and charging 36 million 40-byte searches at 22.95 million/s gives 13.695 + 4.133 − 5.092 + 1.568 = 14.304 s. This is a sensitivity calculation. At 40% credit it becomes 15.32 s. Keeping 136-byte searches for the first two levels instead raises the half-credit case to about 15.35 s. Budget for transcript binding, packing, selection and batching before relying on 15 s. The timed step proxy with no savings and the same search charge is 11.06 s. No end-to-end prover or verifier measurements exist for this variant.

## What still needs to hold

* Agreement minima from the existing grids are 143,313 / 14,280 / 1,089 with retained counts 2¹⁸ / 2²³ / 2²². The screen adds 20 late and degree points plus conservative ambiguity allowances 658 / 49 / 21. The position thresholds out of 2⁶⁴ are 8,277,733,890,486 / 8,027,903,492,669 / 21,333,302,637,708. These pass individual screens. The 20-point allowance is provisional.
* Reprove the 120-bit log accounting with short labels and BEEP. In particular, show that the ambiguous rows can be charged to the agreement loss in the list and folding argument, and recheck all target counts. The script checks selected depth inequalities only. Reverting to 32-byte labels would require repricing the paths.
* Verify aggregate weights and transcript order, pruning before batching, recovered final lane, extraction, fuel, and actual wire layout. Measure certificate replay and verification too. The original entry already exceeded the 75% planning targets for both.

Run python3 docs/competitor-record/fields.py and python3 docs/competitor-record/aggressive.py in the repository Nix shell. Build [sweep.rs](sweep.rs) and [four.rs](four.rs) as r3core examples with the [baseline instructions](README.md). No evaluator or submission files changed.

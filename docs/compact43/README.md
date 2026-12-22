# Compact43 Fast at the 75% target

Use [accepted #901](../../submissions/final/SECURE16.md) at 3d5149f as the baseline. Its 48,786 B is one draw. The expected size under uniform positions is **49,504 B**. Original Compact43 with 43 openings timed out in secure replay. The budget here is 75% of each 20 s request cap, including secure requests. Yukon measured 4.252 s for steps 1–15 plus 10.559 s for step 16 timed, and 9.372 plus **15.084 s** secure. There is no 15 s cap on their sum. The local planning limits for step 16 are 14.044 and 12.883 s respectively.

**First experiment** — halve the last domain and spend the saved time on a tighter opening schedule at the first two levels. Aim for 21/14/11, about **48,439 B**. The principal research question is whether the current random-domain proof can certify 230,000 and 19,000 agreements at its existing list caps. The arithmetic below is a design screen. No proposed schedule has a new Lean certificate or a measured end-to-end time.

## Proof hierarchy

Step 1 proves a leaf. Steps 2–15 each prove the new leaf computation and check the preceding signed child in one proof. Step 16 makes a separate leaf proof in that same format, then a pure node proof verifying that leaf and step 15. Thus **16 intermediate proofs plus one terminal proof**, with 51 code commitments. The terminal proof alone is scored for size. The two child proofs are witnesses, so saving a child byte has no direct effect on the score.

The [active shape](../../submissions/final/prover-src/crates/fs6/src/params.rs#L821-L865) is P17_EVERY with Mask27, including in the p17 build. The four-level P17S parameters and old header comments in prove_b.rs are misleading. K is the coefficient count per column before degree growth, N counts rows. Counts are draws with replacement, separate from oracle trace lengths.

| Proof and level | K | N | Rate | Affine folds | Row B | Cap digests | Draws | Agreement count | Query grind bits |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Child 0 | 131072 | 2²⁰ | 1/8 | 5 | 216 | 32 | 74 | 374305 | 19 |
| Child 1 | 8192 | 2¹⁸ | 1/32 | 4 | 256 | 16 | 45 | 47749 | 18 |
| Child 2 | 512 | 2¹⁷ | 1/256 | 4 | 256 | 8 | 29 | 8935 | 16 |
| Terminal 0 | 65536 | 2²³ | 1/128 | 6 | 208 | 1 | 22 | 252000 | 16.81 |
| Terminal 1 | 4096 | 2²² | 1/1024 | 4 | 256 | 1 | 15 | 23500 | 15.91 |
| Terminal 2 | 256 | 2²² | 1/16384 | 4 | 256 | 1 | 10 | 2080 | 18.38 |

**Children.** Structured additive RS over binary-field coordinates, encoded by additive NTT. The 2²²-word stack starts with 32 lanes, five zero lanes omitted. Later rows hold 16 GF(2¹²⁸) elements. Each cap binds one out-of-domain claim. Fold grinding uses nine bits per round, OOD grinding 17/16/16. The last 516 coefficients go to a nine-round tail. The agreement endpoints sit just above the nominal Johnson counts of 370,728, 46,341 and 8,192. Despite its historical name, Trim228 uses [four trimmed bits](../../submissions/final/prover-src/crates/keccak256/src/lib.rs#L94). The [fallback serialization](../../submissions/final/prover-src/prover/src/smallcaps.rs#L340-L377) sends full 32-byte sibling slots on paths of 15/14/14 edges, without sharing. Its 281,976 B are 71,496 front + 103,600 openings + 3,340 × 32 answer bytes.

**Terminal.** [The encoder](../../submissions/final/prover-src/crates/r3core/src/open6.rs#L4533-L4591) uses independent indexed oracle limbs in GF(2⁶⁴), four coordinates per digest, with replacement. This costs 4,194,304 domain queries. The convolution FFT is internal to multipoint evaluation. The evaluation set itself has no FFT structure. The first 64 logical lanes leave 26 live base words. Later rows have 16 extension elements. A level tag and row feed a full binary Merkle tree with 32-byte digests and a shared multiproof. Across the three trees this is 16,777,216 leaf hashes and 16,777,213 parent hashes. The materialized row arrays total 3.625 GiB across levels.

[The terminal protocol](../../submissions/final/prover-src/crates/r3core/src/open6.rs#L5456-L5520) already implements the central idea of [affine BEEP](https://eprint.iacr.org/2026/2930). Each root seeds six weighted samples. One more is added between rounds, giving 6…11, 6…9, 6…9 active checks, including four pruning samples per layer. At x each pair folds to odd + (α + βx) even. The first two levels send 6 then 4 overflow coefficients and recommit the low part before sampling the preceding rows. Opened rows and carried checks constrain the next claim. The last sends all 260 coefficients. The list caps are 2⁶⁵, 2⁶⁶, 2⁷⁰ at degree bounds 65541, 4099, 259. Agreement fractions 3.004%, 0.560%, 0.0496% already beat the nominal Johnson thresholds 8.84%, 3.125%, 0.781%. See [list conditions through the folds](../../submissions/final/lean/BalancedProof4.lean#L193-L200) and [numerical witnesses](../../submissions/final/lean/Solution.lean#L1753).

## Measured local wall time

Two fresh streams on the i5-14500, eight pinned CPUs, v4p, real oracle. Both passed exact secure replay, regenerated statement checks and 32/32 signature replays with zero mismatches or refusals. The released assembly linked to the published SHA-256. The second stream used an instrumented Rust rebuild. Inputs differ. The measurements exclude startup and include process exit. They do not include badge verification. Compilation on CPUs 16–17 overlapped part of the first secure run. The detailed second stream ran after compilation.

| Released binary, seconds | Wall | First commit | Next two commits | Keccak tree GKR | Sponge | Typed | Inclusive open |
|---|---:|---:|---:|---:|---:|---:|---:|
| Timed 1–15 | 12.528 | 0.964 | 0.371 + 0.155 | 8.055 | 0.524 | 0.181 | 1.028 |
| Secure 1–15 | 17.184 | 2.673 | 0.878 + 0.453 | 8.879 | 0.594 | 0.255 | 2.703 |

The two recommitments are inside open. Child commitment spans total 11.9% timed and 23.3% secure. First-commit work overlaps tree witness generation. The GKR tree timer measures the Keccak computation proof, separate from commitment hashing. Released step 16 took 10.362/13.035 s and produced 49,522 B. Its top-level commit timer covers only L0. The next table isolates work hidden inside open.

| Instrumented step 16, seconds | Preparation + domain | RS evaluation + row allocation | Merkle | Sum |
|---|---:|---:|---:|---:|
| Timed L0 | 0.105 | 4.566 | 0.496 | 5.168 |
| Timed L1 | 0.037 | 1.539 | 0.361 | 1.938 |
| Timed L2 | 0.033 | 0.800 | 0.303 | 1.135 |
| Secure L0 | 0.201 | 4.849 | 1.192 | 6.241 |
| Secure L1 | 0.082 | 1.617 | 0.746 | 2.445 |
| Secure L2 | 0.077 | 0.798 | 0.792 | 1.667 |

Terminal commitments took **8.241/9.469 s timed (87.0%)** and **10.353/12.149 s secure (85.2%)**. The residual 1.228/1.796 s includes the extra leaf, stack placement, other arguments, folds, searches, openings and exit. Proof size was 49,714 B. Optimizing L0 multipoint evaluation by 10% would save about 0.46/0.48 local seconds. A 10% speedup confined to all Merkle timers saves about 0.12/0.27 s. These are local sensitivities, with no phase-specific Zen 4 calibration.
The signed trace entries 282, 335 and 356 have lengths 136, 136 and 4,200 B. Reading the last eight bytes as a little-endian nonce and adding one gives 19,862 / 76,975 / 230,027 trials in the released stream and 144,839 / 1,906 / 26,148 in the instrumented stream. Both last searches were shorter than their 341,606-trial mean, especially the instrumented one. This makes its residual time optimistic. Batching may issue extra requests.

## Where a smaller proof can come from

[screen.py](screen.py) computes expected sizes from occupied prefixes. At depth d the expected occupied count is 2ᵈ(1−(1−2⁻ᵈ)ᑫ). Charge two children per occupied parent minus the occupied children, plus one row per distinct leaf. The baseline has 12,082 fixed bytes, about 10,976 row bytes and 26,446 sibling bytes. L0/L1/L2 respectively contribute 17,025/12,121/8,276 opening bytes before rounding. #901 drew unusually short paths, 718 B below the mean.

For agreement floor A, folds f, threshold T, glue allowance g and q openings the [checked opening inequality](../../submissions/final/lean/CombinedCert.lean#L18161-L18174) is

    (T / 2^64) · (2^128 · ((A + f + 14) / N)^q + g) ≤ 2022 / 2048.

The screen retains g = 66/48/0, the existing front and the existing per-level thresholds unless stated. It solves only this inequality. A lower required floor demands a stronger list theorem. Changes to draw counts also require checking glue, transcript layout and the extractor.

| Heights | Draws | Mean B | Maximum floors at original T | Interpretation |
|---|---|---:|---|---|
| 23/22/22 | 22/15/10 | 49,504 | 252363/23572/2082 | Baseline |
| 23/22/22 | 21/14/9 | 47,233 | 213580/16275/884 | No commitment relief |
| 23/22/21 | 22/15/11 | 49,928 | 252363/23572/2077 | Shrinking L2 alone costs bytes |
| 23/22/21 | 21/14/11 | 48,439 | 213580/16275/2077 | First experiment with revised T below |
| 23/22/21 | 21/14/10 | 47,694 | 213580/16275/1032 | Stronger L2 proof |
| 23/21/21 | 21/14/10 | 47,246 | 213580/8128/1032 | More time margin, L1 below 2K |
| 23/21/21 | 20/13/9 | 45,034 | 177766/5297/433 | Stretch only, L1 near 1.29K |

**Practical compromise.** For 21/14/11 use floors 230000/19000/2080 and T = (33/34/53) × 10¹² respectively. This needs 8.7% and 19.1% lower floors at the first two levels. At height 21 six positions fit per draw, preserving the 5/3/2 transcript block counts after generalizing the Lean five-position rule. The integer check passes with expected nonce trials 559k/543k/348k versus 115k/61k/342k. This adds about 0.93M mostly short requests. The search has geometric tails. At current floors and full domains, simply dropping one opening per level would instead require at least 3.72M/10.47M/675.61M mean trials respectively. The last search absorbs 4,200 bytes per trial. Avoid buying that opening by grinding.

**Time test.** Holding the block size K fixed, halving L2 removes half the evaluation blocks and tree rows. Using half its measured total as a first approximation saves 0.568/0.833 s locally, or 0.606/0.971 s using the repository's 0.936/0.859 local-to-Yukon ratios. Applied to #901 this projects **9.95/14.11 s before extra search and other changes**. The previous worst local secure time 13.423 s would become 12.590 s, leaving just 0.293 s against 12.883 s. The extra 0.93M trials would need roughly 3.2M effective trials/s even at their mean on that conservative baseline. Require fresh secure tail measurements. A separate transcript bind before the long L2 search could replace repeating 4,200 bytes with a short state query, subject to a fresh chain and extractor proof. Halving L1 as well would free about another 1.22 s secure locally.

**Child route.** Applying multi-sample BEEP to the current structured code still needs a beyond-Johnson list theorem for those exact points. A hypothetical 2K agreement with current grinding gives roughly 55/28/16 draws from the opening term alone. Removing 19/17/13 draws would remove about 58.5 kB per child from paths, rows and associated trace answers before extra samples and layout changes. To realize terminal savings, regenerate the typed verifier, reduce trace and sponge work and repack both copies. Removing one live base column saves only 176 B at 22 openings but also avoids 64 MiB of L0 evaluations. A random-domain child design should start on the small later levels. Any change to the shared leaf format also runs inside the tight final request.

**Code choice.** Prioritize the existing random RS proof and its [density bounds](../../submissions/final/lean/BalancedProof8.lean#L1486-L1512). A generic [random puncturing result](https://arxiv.org/abs/2304.01403) needs concrete finite parameters, field and sampling assumptions, list caps through every affine fold, and a bad-domain probability compatible with the log model. The [explicit consecutive or geometric RS construction](https://arxiv.org/abs/2612.20746) requires prime fields and sufficiently large lengths. It cannot directly reuse this binary-field stack. Folded RS needs wider symbols and a compatible extractor. For example, pairing two evaluations per leaf at constant total evaluations halves N and adds 208−32 = 176 B per isolated L0 opening. At 21 draws that penalty alone is about 3.7 kB. Require a demonstrated net saving after additional folds and row width before replacing the code.

**Acceptance gates.** Refit the list witnesses, recheck fold budgets, quota and late-point arguments, positions, nonce widths, encoding, tape offsets and fuel. Benchmark full replay with fresh keys. The [calibration](../../submissions/final/SECURE16.md#submission-901--75-timing-targets) also puts the original verifier at 51.882 ms vs 48 ms and kernel replay at 541.6 s vs 450 s. The prover projection alone does not clear those targets.

## Reproduction

[Raw phase data](times.csv) contains 64 requests. Build names runs and detail denote the released and instrumented binaries. Step 16 commit0 and open_inclusive refer to the terminal node, while child_commit1/2 there refer to the extra leaf. Blank cells were not logged. Use the [local stream procedure](../../submissions/final/SECURE16.md#L807-L816) with one stream per build and add LVM6_R5_LAPS="1" to the environment dictionary inside bench-secure.py. For detail, copy prover-src to .lake/profile and run the following in the repository Nix shell from the root, using the released setup.

```sh
git apply --directory=.lake/profile docs/compact43/timing.patch
as -o .lake/q.o submissions/final/prover/qblob.s
LVM_VARIANT=v4p RUSTFLAGS="-C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq,+vpclmulqdq" \
  cargo rustc --manifest-path .lake/profile/Cargo.toml -j 2 -p lvm6-prover \
  --bin lvm6-prover --release --offline --locked --features embedded-q,p17 \
  -- -C llvm-args=-align-all-functions=6 -C link-arg="$PWD/.lake/q.o"
# Use .lake/profile/target/release/lvm6-prover as the second benchmark binary.
python3 docs/compact43/profile.py .lake/runs/run-* .lake/detail/run-*
python3 docs/compact43/screen.py
```

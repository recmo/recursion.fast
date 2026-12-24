# Using the tighter L0 list bound

The three Lean bounds from the master worktree's `submissions/final/rs-guess` apply to 8,388,608 random coordinates and degree at most 32,773. All three cover the required tuple widths on a common injective support. They change the agreement threshold or the list cap. The extra 658 positions come from the Merkle collision allowance and do not scale with the list cap. The other 20 positions also remain charged.

## First eligible and adaptive search

Run [list_screen.py](list_screen.py) with the 17/11/9 PMF cache as its argument. It checks the integer draw inequality at the full 1,895 allowance and the separate passing-query pool inequality, then solves the adaptive stopping problem again. The ticket is the integer threshold for a uniform 64-bit lane. Trial counts include all three layers and charge the full final batch. The adaptive column uses 223 chunks with the same fallback penalty as the earlier release candidate.

| L0 agreement | List bits | L0 ticket | First eligible mean trials | First eligible p99 trials | Adaptive mean bytes |
|---:|---:|---:|---:|---:|---:|
| 139,937 | 65 | 77,010,469,981 | 1.207 B | 4.339 B | 39,457.76 |
| 139,937 | 44 | 77,010,469,981 | 1.207 B | 4.339 B | 39,457.76 |
| 135,000 | 57 | 141,392,860,623 | 1.098 B | 4.200 B | 39,396.19 |
| 132,000 | 65 | 206,778,922,038 | 1.056 B | 4.152 B | 39,359.62 |

First-eligible proof size stays at 40,134.21 expected bytes because the position draws are independent of ticket success. With optional search, more eligible tickets give the prover a larger choice of paths for the same work. The preferred bound saves **98.14 expected bytes** at 223 chunks. The model's p99.9 work falls from 8.893 to 8.738 billion trials. At 192 chunks the tighter profile predicts 39,403.23 bytes, saving 54.54 bytes against the previous 223-chunk configuration and cutting the nominal trial budget by 13.9%.

With 16 first-layer openings the 132,000 bound permits a ticket of 3,270,508,506. Removing one 192-byte row and repricing its path gives an estimated 39,435.91 first-eligible bytes before any nonce layout changes. The model requires 40 bits for this draw instead of the available 35 to cover 140 mean waits. Its p99 is 27.015 billion trials. Even at 55 ns per trial and zero fixed cost this projects to 52.0 secure seconds. Keep 17 openings.

The 44-bit and 57-bit list caps may also support cheaper seed probes. The current nonce table occupies 48 bytes and reducing the field widths alone does not remove a whole eight-byte slot. No reduction in verifier time, field values, or sibling widths is assumed here.

These estimates require independent random-oracle answers. The benchmark results and certificate of the original 17/11/9 profile do not transfer to a changed threshold. Use the separate `eleven132` staging profile and recheck Lean, the extractor bounds, replay, and the signed verifier before release.

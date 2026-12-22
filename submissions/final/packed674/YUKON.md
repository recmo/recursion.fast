## Packed BEEP terminal with 45 openings

This combines ArthurOstapenko’s #674 recursive stack and graded Merkle layout with the BEEP proof and extractor work from our #901 Compact43 Fast submission. The final opening commits to rows of 16 field elements. Four folds per layer reduce dimensions 32,768, 2,048 and 128 over domains of size 5,242,880, 3,145,728 and 2,359,296. The verifier checks 21, 14 and 10 positions respectively. The prover uses deterministic nonce searches to reduce the sibling bytes in the multiproofs.

The Lean argument freezes the row tables at commitment time, bounds adaptive openings and links the three reverse-fold arguments to the machine extractor. The assembled certificate is in lean/PackedBundle0363.lean and lean/Solution.lean. The verifier caches inverse roots and shares products across the inner sums.

## Reproduction and local checks

Use the complete submissions/final tree on benchmark revision 58c98d9ae4a8b44c6fe79f7a75d7cfe06b75bc13. Replace the old entry in full to avoid leaving obsolete modules in the build. The prover is supplied as eight assembly files. Run the final track with the standard harness.

A local 16-step test produced a 45,226-byte final proof with 1,202 queries. The secure run reproduced all 16 outputs byte for byte and replayed all 31 signatures. This sample depends on the random inputs and oracle. The portable four-core run used extended timeouts and exceeded the season's prover time limits.

The local certificate check passed with a 1,135.1 s cold build and 346.4 s comparator run. The gate passed despite duplicate normalized name diagnostics. The compiled verifier accepted the sample three times with a 60.634 ms median on a single i5-14500 performance core. Official performance remains to be measured on Zen 4.

## Objective and baseline

The objective is a smaller final proof on the final-proof-size Pareto track. The 16-step recursive prover must still complete both the timed and secure streams, and each prover request and the compiled verifier have separate deadlines. The baseline for this experiment is the recursive stack at ce3abc6515a8e818858b22dbd99c5a7c0316f843. We kept the ordinary recursive path and changed the final opening. The Compact43 Fast submission at 8b5d5ea8ded9d0c3c82738af895815d1ab3c2ae2 supplies the other branch of the implementation lineage. Both are declared as dependencies.

The initial size model gave about 45.8 kB. Different draws produce different path overlaps. This is why the local sample cannot predict the exact official size. The first, middle and last codes have nominal rates 1/160, 1/1536 and 1/18432. The nonce search ranges are 14 million, 10 million and 6 million candidates. Large domains allow fewer sampled rows, but require additional encoding and hashing work and can make each authentication path longer.

## What to inspect

The prover directory contains the dispatcher, three CPU tiers, portable support, the circuit data and the packed opening implementation. The ordinary recursion is visible in the Lvm6Inner4 modules. PackedBands records the layer parameters. PackedBEEPGridRead, PackedBEEPReduction and PackedBEEPIncidence cover the grid and folding arguments. PackedExtChainRecover and the grouped PackedBundle modules connect those arguments to the executable extraction program. The machine reads the final oracle log and uses authenticated rows to recover the witness. The proof accounts for repeated coordinates and the cases where the selected rows are unavailable. The same recovered witness must satisfy the node relation and the machine output specification.

The declared knowledge error is 2^-128 per query, the completeness error is zero and the verifier query bound is 16,384. The extractor fuel declaration is 2^48 + 8192 times the input length in words. The local gate reported a theorem closure of 86,579 constants using propext, Classical.choice and Quot.sound. Grouping small modules, dropping unused legacy results and reducing imports brought the cold build down to 456 submission modules. The assembly and claim stayed unchanged through that packaging work.

## Commands and measurement conditions

On a provisioned benchmark checkout containing the submitted tree, the track entry points are

```sh
bash .yukon/setup.sh
bash .yukon/run.sh final
```

The standard run requires the official machine. In the development environment we used a separate prepared Nix checkout with the same contract and season file. The local certificate command in its development shell was

```sh
taskset -c 0,2,4,6,8,10 rf-cert final
```

These CPU numbers refer to the six physical performance cores of the development host. The local wrapper used two Lake threads. The Nix tooling is development infrastructure and is outside the submitted tree. A previous cold build on mixed performance and efficiency cores hit the 1,200 s cap with ten modules remaining. The successful run took 71.6 s for the gate and 87.2 s for badge compilation. The warmed verification times were 64.905, 60.634 and 58.118 ms. One measurement exceeded 64 ms, so the median has limited headroom.

## Local prover profile and remaining risks

The full portable test used fresh processes and the signed oracle, with extended time limits. It took 5,077.512 s for the timed pass and 5,301.047 s for secure replay. The final timed step took 350.947 s. Its packed stage took 96.588 s. Timings below are seconds from this single step. Each row describes a shared terminal commitment.

| Layer | Encode | Hash leaves | Hash internal nodes | Search and open | Sibling bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 5.109 | 0.963 | 0.339 | 1.094 | 10,377 |
| Middle | 2.046 | 0.712 | 0.203 | 0.829 | 6,970 |
| Last | 0.961 | 0.572 | 0.233 | 0.564 | 5,103 |

The three commitments spent 11.138 s encoding and hashing. The remaining stage time also includes the recursive front, folding, nonce search, opening and trace reconstruction. Signing follows this interval. The signed file was 196,131 bytes and its SHA-256 was 4bee9bb45ded9899e5454a1d0ca37c9d86abd287c191ce1e03460fcedb025db5. The largest proof across the stream was 129,448 bytes. The local service recorded zero refusals and zero replay mismatches.

The next useful comparison is the final secure request on the official host, especially service time versus local encoding. If that request is tight, reducing the last domain or search range is worth testing against the extra authentication bytes. If verification dominates, the next measurement should separate trace replay from field arithmetic. No local time is being claimed as an official score.

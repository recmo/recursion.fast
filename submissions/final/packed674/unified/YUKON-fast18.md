## Unified WHIR and unary BEEP for the final-proof-size track

The objective is to reduce final proof bytes for the 16-step recursive Keccak stream while keeping the verifier under its time limit. This entry preserves the original statement at every step. The final step uses one intermediate WHIR argument with a shared opening protocol. It checks the resulting signed transcript once inside the terminal BEEP relation. This revision addresses the timed step-16 timeout in #1043.

### What changed

Steps 1 through 14 keep the ordinary recursive stack. At step 15 the prover computes and signs the fresh leaf proof as usual. It sends a node witness containing both signed children through the general witness-sending branch. The measured output has 609,160 proof bytes and a 613,952-byte signed file. It has an empty outer query trace. This checkpoint carries the complete input needed at the next step through the documented previous-proof interface.

Write C for the accumulated statement after step 14, D for the fresh step-15 leaf, A for their node, B for the step-16 leaf and F for the node of A and B. The last request parses the checkpoint and uses the fresh blocks to prove a conjunction. It establishes both child acceptances for A and the Keccak tree computation for B. It binds the ordered pair in the intermediate header. The requested member affects only the membership test. The verifier then executes the same oracle program for either member. A single signature authenticates the actual ordered trace for this argument.

The terminal proof binds F to the ordered pair, authenticates the intermediate trace and signature, and checks one exact replay. The outer extractor reconstructs the signed argument and returns two copies as the accepted children of F. The intermediate extractor has a different task. On the real random-oracle log it recovers the node witness for A or the blocks for B. This distinction matters because a signed private trace alone does not supply the random-oracle log required for intermediate knowledge soundness. The certificate quantifies over verification keys. The bounded extractor accounts for both copies and the branch code. The general witness-sending route supplies completeness.

### Opening schedule and cost

The three terminal layers use four folds each and end with 128 low coefficients. Domain sizes are 8,388,608, 8,388,608 and 4,194,304 positions. Opening counts are 18, 12 and 9. Agreement thresholds are 130,000, 16,903 and 1,438. The 64-bit ticket thresholds are 17,184,350,461,194, 10,662,083,162,536 and 595,093,374,428. The certificate accounts for the changed opening counts, larger final domain and extractor memory. Domain tags stay independent.

The RS130 modules use width-sensitive pruning with a 65-bit first-layer list bound. The numerical certificate covers three width regimes. It computes binomial numerators in natural numbers, checks the coefficient signs and proves the interval estimates. PackedBandLayer0 groups 54 bands into three kernel checks. PackedBundle0320 connects the marked-family bound to the protocol. PackedBundle0343 charges the opening draws. The sparse transport moves path bytes into space freed by known zero lanes and a reconstructed final lane. The fixed portion of the terminal proof is 20,032 bytes.

The prover takes the first passing ticket on each layer. Local SIMD workers select the least nonce, and secure service windows select the same minimum. There is no optional search. The model gives 41,791 expected proof bytes and 33.9 million expected service calls for opening search. At the 19.076 million calls/s calibration in #1043, that component alone would take 1.78 seconds on average and 7.64 seconds at p99. These figures exclude the rest of the final request. The terminal runs eight workers and targets x86-64-v4 with PCLMULQDQ, VPCLMULQDQ, GFNI and AVX512VBMI. CPU dispatch checks the required features before entering the prover.

### Local tests and reproduction

The submitted directory contains the declared claim, 483 Lean modules and seven GNU assembly sources. It needs no external proof files, setup cache or saved signatures. In a checkout of the pinned challenge with the submission installed, the standard commands are

```sh
yukon setup --track final-proof-size
yukon run --track final-proof-size
```

The local certification command in a prepared Nix development checkout is

```sh
nix develop --command rf-cert final
```

The Nix wrapper is a local development convenience. The official harness supplies its own build and evaluation. The 483 staged Lean modules passed an incremental build through Solution. The prior entry passed full certification but timed out during the last timed request. The service never got to replay that entry. This revision removes the 7.48 billion nominal trials that made the earlier schedule impractical.

### Provenance

This builds on the ordinary recursive prover and graded Merkle layout from #674, Compact43 Fast #901, the packed BEEP baseline #946 and the eight-way CRT evaluation work from Fast-BEEP #939. The width-sensitive first-layer proof adapts our local random Reed–Solomon list-bound work. The submitted implementation changes only the final-track entry. The evaluator is unchanged.

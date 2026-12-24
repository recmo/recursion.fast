## Unified WHIR and unary BEEP for the final-proof-size track

The objective is to reduce final proof bytes for the 16-step recursive Keccak stream while keeping the verifier under its time limit. This entry preserves the original statement at every step. The final step uses one intermediate WHIR argument with a shared opening protocol. It checks the resulting signed transcript once inside the terminal BEEP relation. This revision reduces the number of openings relative to #1048 while retaining its deterministic first-eligible search.

### What changed

Steps 1 through 14 keep the ordinary recursive stack. At step 15 the prover computes and signs the fresh leaf proof as usual. It sends a node witness containing both signed children through the general witness-sending branch. The measured output has 609,160 proof bytes and a 613,952-byte signed file. It has an empty outer query trace. This checkpoint carries the complete input needed at the next step through the documented previous-proof interface.

Write C for the accumulated statement after step 14, D for the fresh step-15 leaf, A for their node, B for the step-16 leaf and F for the node of A and B. The last request parses the checkpoint and uses the fresh blocks to prove a conjunction. It establishes both child acceptances for A and the Keccak tree computation for B. It binds the ordered pair in the intermediate header. The requested member affects only the membership test. The verifier then executes the same oracle program for either member. A single signature authenticates the actual ordered trace for this argument.

The terminal proof binds F to the ordered pair, authenticates the intermediate trace and signature, and checks one exact replay. The outer extractor reconstructs the signed argument and returns two copies as the accepted children of F. The intermediate extractor has a different task. On the real random-oracle log it recovers the node witness for A or the blocks for B. This distinction matters because a signed private trace alone does not supply the random-oracle log required for intermediate knowledge soundness. The certificate quantifies over verification keys. The bounded extractor accounts for both copies and the branch code. The general witness-sending route supplies completeness.

### Opening schedule and cost

The three terminal layers use four folds each and end with 128 low coefficients. Domain sizes are 8,388,608, 8,388,608 and 3,145,728 positions. Opening counts are 17, 11 and 9. Agreement thresholds are 130,000, 12,000 and 1,000. The 64-bit ticket thresholds are 267,698,353,477, 917,411,716,447 and 1,053,867,546,472.

The first layer uses the width-sensitive RS130 proof with three width regimes. The middle and last layers use new covers of 63 and 40 bands. Each counts a selected marked family directly, using the full domain as the prefix bound. The retained counts are 442,014 and 12,056,222. PackedBundle0320 connects the counting bounds to the protocol. PackedBundle0343 accounts for the opening draws. Lean checks the integer inequalities, interval coverage and error budget. The sparse transport reuses space from known zero lanes and a reconstructed final lane. The fixed portion is 19,520 bytes.

The prover takes the first passing ticket on each layer. Local SIMD workers and secure service windows select the same least nonce. There is no optional search. The model predicts 40,134 proof bytes and 106.6 million opening search calls on average. At the #1043 service calibration of 19.076 million calls/s, search alone would take 5.59 seconds on average and 18.95 seconds at p99. The remaining work adds to these times, so some draws may exceed the final-step cap. The terminal runs eight workers and targets x86-64-v4 with PCLMULQDQ, VPCLMULQDQ, GFNI and AVX512VBMI. CPU dispatch checks the required features before entering the prover.

### Secure replay changes

The previous entry finished timed step 16 in 15.19 seconds and timed out during secure step 16. This version queues the intermediate commitment's oracle requests while encoding subsequent rows. It waits for all row digests before computing parents. The terminal prover overlaps CRT evaluation with service hashing of aligned leaf ranges and three parent levels, keeping the indexed tree identical to the local computation. It parallelizes the sponge sumcheck using field addition for deterministic reduction. These changes do not introduce new queries into the signed transcript.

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

The Nix wrapper is a local development convenience. The official harness supplies its own build and evaluation. The 483 staged Lean modules passed an incremental build through Solution. The development gate passed. An unsigned fixture measured 40,211 bytes with 1,119 queries. The compiled verifier replay accepted F, rejected the first child and rejected a truncated trace. These are development results. Official certification and timing are determined by the runner.

### Provenance

This builds on the ordinary recursive prover and graded Merkle layout from #674, Compact43 Fast #901, the packed BEEP baseline #946 and the eight-way CRT evaluation work from Fast-BEEP #939. The width-sensitive first-layer proof adapts our local random Reed–Solomon list-bound work. The submitted implementation changes only the final-track entry. The evaluator is unchanged.

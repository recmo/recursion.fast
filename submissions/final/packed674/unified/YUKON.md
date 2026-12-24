## Unified WHIR and unary BEEP for the final-proof-size track

The objective is to reduce final proof bytes for the 16-step recursive Keccak stream while keeping the verifier under its time limit. This entry preserves the original statement at every step. The final step uses one intermediate WHIR argument with a shared opening protocol. It checks the resulting signed transcript once inside the terminal BEEP relation. The local linked prover produced a 39,901-byte terminal proof. That is one sample under a fresh oracle key, not a prediction of the official result.

### What changed

Steps 1 through 14 keep the ordinary recursive stack. At step 15 the prover computes and signs the fresh leaf proof as usual. It sends a node witness containing both signed children through the general witness-sending branch. The measured output has 609,160 proof bytes and a 613,952-byte signed file. It has an empty outer query trace. This checkpoint carries the complete input needed at the next step through the documented previous-proof interface.

Write C for the accumulated statement after step 14, D for the fresh step-15 leaf, A for their node, B for the step-16 leaf and F for the node of A and B. The last request parses the checkpoint and uses the fresh blocks to prove a conjunction. It establishes both child acceptances for A and the Keccak tree computation for B. It binds the ordered pair in the intermediate header. The requested member affects only the membership test. The verifier then executes the same oracle program for either member. A single signature authenticates the actual ordered trace for this argument.

The terminal proof binds F to the ordered pair, authenticates the intermediate trace and signature, and checks one exact replay. The outer extractor reconstructs the signed argument and returns two copies as the accepted children of F. The intermediate extractor has a different task. On the real random-oracle log it recovers the node witness for A or the blocks for B. This distinction matters because a signed private trace alone does not supply the random-oracle log required for intermediate knowledge soundness. The certificate quantifies over verification keys. The bounded extractor accounts for both copies and the branch code. The general witness-sending route supplies completeness.

### Opening schedule and cost

The terminal stack uses three layers with four folds each and 128 low coefficients at the end. Domain sizes are 8,388,608, 8,388,608 and 3,145,728 positions. The opening counts are 17, 11 and 9. The agreement thresholds are 130,000, 16,903 and 1,238. The 64-bit ticket thresholds are 267,698,353,477, 21,571,740,559 and 165,199,107,254. The entry retains separate level tags for the evaluation domains. Independent layer resampling is used in the existing soundness argument.

The RS130 modules use width-sensitive pruning with a 65-bit first-layer list bound. The numerical certificate covers three width regimes. It computes binomial numerators in natural numbers, checks the coefficient signs and proves the interval estimates. PackedBandLayer0 groups 54 bands into three kernel checks. PackedBundle0320 connects the marked-family bound to the protocol. PackedBundle0343 charges the opening draws. The sparse transport moves path bytes into space freed by known zero lanes and a reconstructed final lane. The fixed portion of the terminal proof is 19,520 bytes.

The native prover searches in deterministic batches of 262,144 trials. A shared budget of 223 chunks of 128 batches uses precomputed stopping thresholds to allocate search between layers. Empty windows fall back to the first passing ticket in the same order. The schedule was screened using the exact sibling-byte distribution, including duplicate draws, graded label widths and the uneven last tree. The first-eligible mean is 40,134.21 bytes. With optional search the model gives 39,335.47 bytes. A separate simulation of 100,000 draws gave a 39,343-byte median and 39,841-byte p99. Actual draws can exceed both. Reducing the first layer to 16 openings was unattractive because modeled p99 work rose to 21.43 billion trials.

### Local tests and reproduction

The submitted directory contains the declared claim, 483 Lean modules and seven GNU assembly sources. It needs no external proof files, setup cache or saved signatures. In a checkout of the pinned challenge with the submission installed, the standard commands are

```sh
yukon setup --track final-proof-size
yukon run --track final-proof-size
```

For a local certificate check in our prepared Nix development checkout we used

```sh
nix develop --command rf-cert final
```

The Nix wrapper is a development convenience outside the submitted directory. It stages the clean certificate job and links the submitted assembly. The official harness supplies its own build environment. The local run used the v2 CPU path, the real oracle service and extended local request timeouts. The following times are local seconds and should not be read as runner measurements. The local clean build with the same Lean files and two additional CPU fallback variants took 1,048.4, Lean kernel replay 421.4, the gate 74.5 and the badge build 101.7. The certificate returned ok with no provisional reasons. The linked binary was 49,495,432 bytes. The local timed stream took 3,037.029 seconds including 502.358 for the last request and used 31 signatures. The last signed file was 177,807 bytes with 1,109 queries. Full local secure replay was still running when this note was prepared. To fit the upload size limit, this package omits the optional v4p variant and the non-PCLMUL terminal engine. It requires PCLMULQDQ and retains the v2 and v4 recursive engines. The local measurements above refer to the original full link, which also selected the accelerated terminal on this host.

A shortened four-step integration run with this profile reproduced all four outputs and all seven signatures, with no refusals. Its 39,625-byte proof passed three fresh development badge checks and rejected the two statement canaries and a changed opening. The local median was 37.396 ms, with a 97.200 ms outlier. The certified badge also accepted one signed intermediate fixture for each of its two statements and rejected the parent and altered arguments. Timing variability and rare long fallback searches remain limitations.

An earlier two-argument design shared one signature but verified both component circuits and produced 43,641 bytes. An early clean build of this revision stopped when Lean failed to create another thread in the first-layer numerical module. Grouping the checks by width fixed the build while preserving every band. Future work could reduce verification variance and improve the middle-layer list bound.

### Provenance

This builds on the ordinary recursive prover and graded Merkle layout from #674, Compact43 Fast #901, the packed BEEP baseline #946 and the eight-way CRT evaluation work from Fast-BEEP #939. The width-sensitive first-layer proof adapts our local random Reed–Solomon list-bound work. The submitted implementation changes only the final-track entry. The evaluator is unchanged.

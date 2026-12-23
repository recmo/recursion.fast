# One-to-one terminal compression experiment

The [41-opening release](../YUKON.md) at `d219d67` remains the certified baseline. This directory contains two experiments. The native handoff uses private state retained during an ordinary merge. The smaller proof-only input below still lacks a succinct authentication argument.

## Native handoff with retained child evidence

[transcode.py](transcode.py) runs the ordinary mode-2 Pure4 prover at the final merge. After both stream writers finish and before the sponge uses their buffer, the prover retains the 65,536 words starting at word 327,680. Those two regions include both traces and both signatures. They are private scratch space within the final request. The prover finishes the 95,800-byte merge and takes the previous statement, right leaf statement, public key and 44-coordinate input accumulator from its header. The fresh data root opens the right leaf statement.

The packed prover receives null pointers for both native child objects. It restores the two regions in a fresh stack, reconstructs the terminal witness and proves the same node relation. Only the final packed proof is signed for this node. The intermediate merge never becomes a child or an additional stream output.

This construction re-proves the original node with retained evidence. It does not establish that the Pure4 opening itself verifies inside BEEP. In particular it cannot compress an arbitrary signed Pure4 file obtained after the request has ended. The extra Pure4 opening adds work, and the final argument still has the baseline packed proof's size distribution. The 512 KiB snapshot is not a reduction in the input to BEEP.

[Handoff.lean](Handoff.lean) proves that restricting the stack to these regions preserves the signed children, that the packed extractor's witness equals the witness read from those regions of the packed stack's Pure4 view, and that opening the right leaf preserves the statement. This does not certify the assembly implementation. The release uses the unchanged packed certificate and machine extractor to verify its output independently.

After preparing the [baseline](../YUKON.md), run `bash submissions/final/packed674/unary/package.sh` in the same Nix shell. It stages the handoff in a fresh directory, checks the size caps and prints the archive hash and path. Extract the archive in a prepared organiser checkout with an empty `submissions/final`, then run `rf-cert final`. Use the resulting binary with [replay.py](../integrated/replay.py) and `--require-packed` to check the full stream. The short diagnostic uses a different terminal selector and must stay outside the package.

## What ran

[inner.py](inner.py) checks the hash of each #674 assembly tier and selects the ordinary merge at both the setup and proving branches. The resulting executable links the original three tiers without the packed BEEP prover. At step 16 it combines the previous accumulator and the fresh leaf using Pure4 mode 2. It preserves the statement and produces a signed intermediate proof for diagnostics.

The local 16-step portable run with seed 674 produced 95,800 proof bytes and 886 queries at step 16. The signed file was 258,655 bytes. Secure replay reproduced all 16 outputs and all 31 signatures with zero mismatches or refusals. The timed and secure streams took 3,160.000 s and 3,020.253 s with extended timeouts. Direct verification of the signed merge by the compiled baseline badge took a median of 4,103.592 ms in three fresh processes. This is far above the 64 ms verifier cap.

[witness.rs](witness.rs) and [Unary.lean](Unary.lean) independently encode the private input as the 95,800 proof bytes followed by 886 answers of 32 bytes each. The two encoders agreed on all 124,152 bytes (15,519 little-endian words). No query strings or signature are stored. Lean regenerates the query strings by advancing the actual Pure4 verifier and checks that the reconstructed trace and proof match the original signed file. The compiled badge checks the full decision on that same file. These checks also reject changed statements, oracle answers and malformed lengths.

[opening.rs](opening.rs) zero-pads the input to 8,192 field elements and commits to 16 columns of dimension 512 over 131,072 evaluation points. The opening uses four folds, 18 positions and the terminal polynomial. Its challenge binds the verification key, statement and commitment. The isolated test with a public fixture oracle produced **20,281 bytes**. This measures one evaluation proof only. It excludes circuit auxiliaries, the recursive verifier argument and authentication of the hidden oracle queries. The experimental dimensions lack a new numerical soundness certificate. The result cannot be compared directly with the 43,301-byte complete proof.

## Soundness boundary

The contract still asks for the two original children of the same statement. [Unary.lean](Unary.lean) proves that an accepting Pure4 trace round-trips through the private encoding, that the reference check asks at most 886 queries, and that under the existing good-log and potential bounds its acceptance gives the original relation witness via `inner4_branch_extract`. The latter requires the answers to belong to the same functional oracle log. The reference computation checks every answer by reissuing its exact query.

The outstanding problem is how the public verifier can establish that condition when the query strings are private. A signature alone cannot establish it in a theorem quantified over every verification key. Merely proving that the Pure4 circuit accepts a supplied trace would drop a premise of `check_extract`. A full design also needs to connect the circuit claims to the opening, certify the combined budget and implement extraction from the outer proof and log.

### Why the ordinary node works

The [relation](../../../../RecursionFast/Contract/Relation.lean#L157) permits any proof architecture. For an accepted signed proof of `c` and an accepted signed proof of `d`, `signed_next_node` gives a witness for `nodeStmt c d`. At step 16 the required statement is already `c = nodeStmt c15 leaf16`. Appending another child would advance the statement. A wrapper preserving `c` must let the extractor recover a witness for `c` itself.

The [certificate](../../../../RecursionFast/Contract/Certificate.lean#L24) allows the adversary to possess the signing key. The [knowledge theorem](../../../../RecursionFast/Contract/Security.lean#L159) supplies the extractor with the final proof, statement and actual oracle log. A private signed trace is a different object. In [Unary.lean](Unary.lean), `signed_replay_gap` shows that even a fully accepted nonempty signed proof need not replay against a separate log. This lemma uses an empty log to isolate the missing implication. It does not rule out a wrapper that enforces additional constraints on its log.

For the existing extraction route, `authenticate_iff` gives the exact replay condition. Every query and answer pair must appear in the functional log. The verifier can reissue all queries if it can reconstruct their inputs. [Replay.lean](Replay.lean) checks this on the signed fixture and removes all copies of the first query from a separate log to test rejection. The fixture has 879 distinct queries occupying 121,727 input bytes. These counts describe the current encoding, not a lower bound. Publishing the 95,800-byte proof already suffices to regenerate the queries adaptively, but exceeds the size target.

Another possible construction would extract the two child proofs from private data and independently establish both acceptance checks and the node digest inside the outer argument. An untrusted private log could help reconstruct the children in this construction. Its contents alone would never authorize acceptance. This requires more than the isolated opening tested here.

### Direct verification experiment

[Fast.lean](Fast.lean) factors regular register sums and tabulates sponge terms. It proves equality to the original verifier and reuses the packed certificate. The diagnostic build imported `Fast` in the generated Solution and used `Packed674.Unary.Fast.candidate` and `Packed674.Unary.Fast.certified`. The local kernel gate and badge build passed. Three fresh checks of the same step-16 proof took 459.757, 467.097 and 465.170 ms. The median remains above 64 ms. This optimization changes neither the proof format nor extraction. It is excluded from the baseline release.

## Reproduce

Use the repository Nix development shell and the [baseline build instructions](../YUKON.md). Keep the generated source tree and the completed certificate run. Set `CERT_RUN` to the directory containing its `certificate.json` and `ORACLE` to the path of rf-oracle. The stream directory must be fresh. For another run choose a new directory.

```bash
p=submissions/final/packed674
out=.lake/674work/unary
bash "$p/unary/build.sh"
python3 "$p/integrated/replay.py" "$out/inner" "$ORACLE" "$out/stream" \
  --require-inner --timeout 1200 --request-lock /tmp/rf674-native.lock
bash "$p/unary/check.sh" "$CERT_RUN" "$out/stream" 16
```

The check can reuse any completed mode-2 stream fixture by specifying its directory and step. It compiles the reference proofs against the baseline Lean modules and runs Rust tests, opening verification, mutation tests, byte comparison and the compiled badge. The opening uses a separate public test oracle. Only the ordinary merge ran against the signing and replay service.

# One-to-one terminal compression experiment

The [41-opening release](../YUKON.md) at `d219d67` remains the certified baseline. This directory implements the final merge, the private input to a unary circuit, a reference relation and an isolated BEEP evaluation proof. It does not yet produce a compressed recursive proof.

## What ran

[inner.py](inner.py) checks the hash of each #674 assembly tier and selects the ordinary merge at both the setup and proving branches. The resulting executable links the original three tiers without the packed BEEP prover. At step 16 it combines the previous accumulator and the fresh leaf using Pure4 mode 2. It preserves the statement and produces a signed intermediate proof for diagnostics.

The local 16-step portable run with seed 674 produced 95,800 proof bytes and 886 queries at step 16. The signed file was 258,655 bytes. Secure replay reproduced all 16 outputs and all 31 signatures with zero mismatches or refusals. The timed and secure streams took 3,160.000 s and 3,020.253 s with extended timeouts. Direct verification of the signed merge by the compiled baseline badge took a median of 4,103.592 ms in three fresh processes. This is far above the 64 ms verifier cap.

[witness.rs](witness.rs) and [Unary.lean](Unary.lean) independently encode the private input as the 95,800 proof bytes followed by 886 answers of 32 bytes each. The two encoders agreed on all 124,152 bytes (15,519 little-endian words). No query strings or signature are stored. Lean regenerates the query strings by advancing the actual Pure4 verifier and checks that the reconstructed trace and proof match the original signed file. The compiled badge checks the full decision on that same file. These checks also reject changed statements, oracle answers and malformed lengths.

[opening.rs](opening.rs) zero-pads the input to 8,192 field elements and commits to 16 columns of dimension 512 over 131,072 evaluation points. The opening uses four folds, 18 positions and the terminal polynomial. Its challenge binds the verification key, statement and commitment. The isolated test with a public fixture oracle produced **20,281 bytes**. This measures one evaluation proof only. It excludes circuit auxiliaries, the recursive verifier argument and authentication of the hidden oracle queries. The experimental dimensions lack a new numerical soundness certificate. The result cannot be compared directly with the 43,301-byte complete proof.

## Soundness boundary

The contract still asks for the two original children of the same statement. [Unary.lean](Unary.lean) proves that an accepting Pure4 trace round-trips through the private encoding, that the reference check asks at most 886 queries, and that under the existing good-log and potential bounds its acceptance gives the original relation witness via `inner4_branch_extract`. The latter requires the answers to belong to the same functional oracle log. The reference computation checks every answer by reissuing its exact query.

The outstanding problem is how the public verifier can establish that condition when the query strings are private. A signature alone cannot establish it in a theorem quantified over every verification key. Merely proving that the Pure4 circuit accepts a supplied trace would drop a premise of `check_extract`. A full design also needs to connect the circuit claims to the opening, certify the combined budget and implement extraction from the outer proof and log.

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

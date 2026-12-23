# Unified intermediate prover

`prove::prove_signed` consumes the checked step-15 children and the fresh
step-16 bytes. Pass the installed oracle and `|qs| service.sign(qs)` for the
current request. The callback runs once after the shared opening. The caller
must check the previous statement when decoding the checkpoint and the final
statement when consuming the resulting signed proof.

The low half of the 22-bit logical stack holds two signed verifier witnesses.
Each uses the original setup matrix. A preliminary evaluation recovers the
public accumulator limbs, then the original matrix is restored and checked.
The high half holds the raw leaf and tree. The prover commits before drawing
either reduction's challenges. The tree and two-child sponge each return a
ring claim. The typed reduction adds four claims to the sponge's 32. The
shared opener batches these with 12 tree claims and two out-of-domain claims.

## Reproduction

Run in the repository Nix shell. Set `PACKED674_STAGE` to the prepared native
release directory if it is outside `.lake/674work/native-agent/release`.
The stream directory must contain `setup/lvm6-q.bin`,
`setup/lvm6-q-leaf.bin`, `proof-15.bin`, `vk.hex` and the concatenated
32-byte `statements`. Use a fresh 4 MiB leaf file.

```bash
w=submissions/final/packed674/unified/witness
bash "$w/check.sh" "$stream" "$leaf"
bash "$w/check-tree.sh" "$stream" "$leaf" "$out" joint
```

The joint fixture uses a local test oracle, emits unsigned `joint.bin` and
`joint.trace`, checks each answer and checks the query length schedule. Run
`native/CheckJoint.lean` with `$out` in the assembled Lean environment to
replay both statements. For isolated tests omit `joint` for the tree or pass
`sponge` for the sponge, then run `CheckTree.lean` with the output directory
and the same optional `sponge` argument.

`bash "$w/stage.sh" "$out"` generates a standalone crate ready for replacing
the fixture main with the service driver. The staged Keccak crate uses all
25 output lanes and pads the three eight-round sponge segments with a zero
state and zero round constants. These changes apply only to the new crate.

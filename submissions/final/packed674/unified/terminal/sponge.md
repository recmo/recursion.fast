# Native terminal stack and endpoint tests

The terminal opening sees two low-subfield limbs per K word.
`stack::write` writes post-round states 4, 8, 12, 16, 20 and 24 at
stride 2,560 and returns the pre-permutation inputs. Its last 59 physical
rows are full permutations on zero inputs. The 1,152 additional virtual
rows of the 29/32 sponge GKR all refer to physical row 2,559.
`stack::place` writes the two runs of committed pages and the 13 bit planes.
`stack::view` reads the sparse typed input, including unused zero windows.

For a signed intermediate file J, run these checks inside the Nix shell
from the repository root. Set `PACKED674_STAGE` to the prepared native
release if it differs from `.lake/674work/native-agent/release`.

```bash
t=submissions/final/packed674/unified/terminal
bash "$t/check-stack.sh" "$out" "$J"
CHECK_SPONGE=1 bash "$t/check-stack.sh" "$out" "$J"
```

Omit the last argument to test the full layout on a synthetic signed trace
with exactly the unified query schedule. The fixture has no valid WHIR
argument. The stack check separately computes all 3,712 permutations,
reads each virtual input and reconstructs every K word from its tower
limbs. The weight check uses deterministic field challenges to compare
both GKR endpoints against direct evaluation of the bit tensors, then
reconstructs the batched claim from all 32 conjugate evaluations.

The two nonzero virtual trace padding words are at indices 34,875 and
34,883. The bottom sponge claim receives their affine contribution from
`padding`, affecting bits 0 and 63 of lanes 8 and 16 of row 2,051. The
plain typed claim separately removes `typed_padding`, `typed_public`
(including the one input) and `plane`, then scales by the inverse of
the K element with lane value 3. The 13 planes are included in the ring
batch with the square of the sponge batching challenge.

# Can one early root authenticate the next BEEP layer?

The answer is yes at the level of deterministic row evaluation. The direct
construction is too expensive. No complete knowledge-soundness theorem or
competitive fused protocol is claimed here.

## Where the dependency enters

[The checked schedule](../../../lean/Lvm6FormatP17B.lean#L130) absorbs cap 0,
then derives OOD points and executes the typed and sponge reductions. A
level sends a table and samples challenges for each of four affine folds,
then sends high coefficients and cap 1, then samples OOD points and L0
positions. L1 positions come later still. Fiat–Shamir must retain these
dependencies. A prover cannot choose the L0 word after seeing the folds,
or choose either word after seeing the positions that test it.

Canopy §6, Figures 3–4, commits to a codeword of block roots before the
OOD challenge. Appendix D, Figure 9, shares a proximity reduction across
input words but queries each input. A common index in two independently
constructed trees does not authenticate both under one path. Adding an
early root as a prefix to later leaf hashes proves which root was named.
It does not prove that the claimed early symbol is the one at that index.
Sending one folded linear combination per row has the same gap unless its
connection to the early vector is itself proved. A digest of the full
early root list also needs an opening proof. The verifier has no access to
the prover's random-oracle log.

## Construction with a virtual second oracle

1. Build the ordinary lower L0 blocks. Encode their roots into Canopy
   columns Y on the prospective L1 domain. For each position i define
   D_i as low-message reduction modulo the vanishing polynomial, followed
   by the L1 lane split, re-encoding and evaluation at i. These operations
   are linear over the working field. See [lowMsgF](../../../lean/Lvm6WhirMsg.lean#L147)
   and [splitE](../../../lean/Lvm6WhirWok.lean#L222). For initial lane
   polynomials P_l form a table T_i[j,l] = D_i(X^j P_l).
2. Commit once, before the first challenge, to indexed leaves containing
   (Y_i,T_i). Bind the protocol version, vk, statement, domains, row
   encoding, cap and lengths. Use distinct oracle tags for each purpose.
   Keep the early Canopy OOD check and all existing challenge barriers.
3. For each affine fold G + aF + bXF, update the projected row at shift j
   to T[j,G] + a T[j,F] + b T[j+1,F]. The shift occurs before reduction.
   This avoids assuming that projection commutes with multiplication by X.
   After the folds, shift zero is the L1 row. Keep the high-coefficient
   messages and their original checks. Bind a virtual L1 descriptor
   containing the early cap, fold transcript and high messages in the
   position previously occupied by cap 1, before the ensuing OOD challenges.
4. Bind the touched L0 roots and all claims before the random batching
   coefficients. Reduce the Canopy and L1 obligations on a compatible code
   before drawing common positions. At each position open the full early
   leaf once, use its Y part and derive the L1 part locally. The typed
   encodings and shared draw law need new proofs. No ordinary Merkle
   authentication of a second root is needed in this construction.

[CanopyOrder.lean](CanopyOrder.lean) checks the generic affine recurrence,
its specialization to linear projection and shift, finite shift depth and
the transfer of pointwise uniqueness to two deterministic projections.
The proof is independent of an honest prover representation for the last
property. It does not instantiate the submission's linear maps or establish
oracle binding. The lemma assumes uniqueness locally, which would have to
be discharged on a good log event. No such assumption was added to the
submission.

## Remaining security gates

* Prove a joint early partial-word extraction invariant. Before each
  challenge the assigned leaves must be fixed, and later completion of an
  unassigned leaf must be handled by the actual log potential and its
  error charge. Pairwise uniqueness after the run alone is insufficient.
  Freeze the whole row, including the basis part. On malformed tables
  define the same virtual oracle for every draw and prove the reduction
  for arbitrary tables. The ordinary L0-to-L1 consistency test still
  carries the burden of checking that the virtual word is correct.
* The Canopy code uses an injective 256-bit digest embedding. BEEP uses
  128-bit extension elements. A common domain alone does not give a common
  code. Prove compatible field decomposition, joint list recovery, OOD
  separation, adaptive batching and query bounds. Keep independent domain
  tags across unrelated levels. In particular do not reuse the existing
  independence lemma for two views of one leaf (see [domain notes](../README.md#shared-evaluation-domains)).
* The extractor must decode both views from the actual query log, including
  the ordered challenge transcript, with no external key or private log.
  Reprice error, query sizes, output, computation and program length. Signed
  child replay supplies no shortcut for this argument.

## Cost and design decision

The [rate screen](Canopy.md#joint-rate-tuning-and-batching-sensitivity) gives
a 1,358-byte saving for 11 later openings, allowing only 123 extra bytes
per opening if there is no other new overhead. At 4/4/4 each projected row
has 16 coordinates. The number of distinct lane-shift pairs needed is
the sum of one plus the number of F branches along each path, or
2^f + f·2^(f−1) = 48 for four folds. A straightforward field encoding
takes 12,288 bytes per row versus 256. Even four-byte coordinates, a
hypothetical compression, take 3,072 bytes. This costs 30,976 extra bytes
and about 9.25 extra permutation-equivalent seconds at the #1053 proxy
rate before encoding. The 16-byte variant adds 132,352 bytes and 39.21 s.

[canopy_order.py](canopy_order.py) also scans 1–6 folds at each level,
10–14 total, varying cut depth and scaling draw counts inversely with log
expansion at fixed nominal domains. The cheapest four-byte scenario is
48,616.5 bytes at 1/5/5 folds and 29/14/10 draws. The 16-byte minimum
is 59,306.1 bytes at 1/4/5. These optimistic screens omit nonce repacking
and resource checks. The 29-draw schedule already exceeds the current
first-layer draw allocation. These are estimates for the explicit table,
not lower bounds for other representations.

The useful remaining question is whether one can authenticate the
challenge-selected projection without transmitting the table. At the
28/18 into 32/11 point the total incremental proof for *all* selected
projections and any extra transcript must cost less than 1,358 bytes to
beat ordinary Merkle on size. With 11 direct openings that means at most
379 bytes for the projected-row representation in place of each 256-byte
L1 row, separate from the already priced Canopy symbols. A new batched
linear-functional opening would need to meet this budget and the early
partial-word invariant above. Equal query indices or a second Merkle
proof alone do not achieve it.

    sp=submissions/final/packed674/unified/sparse
    nix develop --command lean "$sp/CanopyOrder.lean"
    nix develop --command python3 -B "$sp/canopy_order.py"

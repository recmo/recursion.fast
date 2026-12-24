import PackedInner

/- Private handoff for a mode-2 Pure4 merge. The terminal prover gets the
   stream lanes before sponge evaluation, not the two native Signed objects.
   These lemmas describe the layout. The packed certificate independently
   checks the final argument even for a dishonest native prover. -/
namespace Packed674.Unary.Handoff
open RecursionFast LeanVM.Parameters Lvm Lvm6 Lvm6.NodeB
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Node
set_option autoImplicit false

/-- Two consecutive 32,768-word lanes at slots 10 and 11. -/
def retain (q : Stack) : Stack := fun i =>
  if 327680 ≤ i ∧ i < 393216 then q i else 0

theorem stream (q : Stack) (k : ℕ) (hk : k < 2) :
    wsOfQ4 k (retain q) = wsOfQ4 k q := by
  unfold wsOfQ4
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [retain, ite_eq_left (show 327680 ≤ 2 ^ 15 * (10+k) + i ∧
    2 ^ 15 * (10+k) + i < 393216 by omega)]

theorem signature (q : Stack) (k : ℕ) :
    sigOfQ4 k (retain q) = sigOfQ4 k q := by
  unfold sigOfQ4
  apply Lvm6.Node.Dep.sigAt'_congr
  intro i hi
  apply congrArg FK.ofBF64
  unfold retain
  exact ite_eq_left (by split_ifs <;> omega)

/-- Read both signed children directly from the stored lanes. -/
def children (a b : Digest) (q : Stack) : Wit :=
  let l := Q.decode6 planPure4_t7 (wsOfQ4 0 q)
  let r := Q.decode6 planLeaf4_t8 (wsOfQ4 1 q)
  .node a b ⟨reassemble4 planPure4_t7 l, l, sigOfQ4 0 q⟩
            ⟨reassemble4 planLeaf4_t8 r, r, sigOfQ4 1 q⟩

theorem retain_children (a b : Digest) (q : Stack) :
    children a b (retain q) = children a b q := by
  simp only [children, stream q 0 (by decide), stream q 1 (by decide),
    signature q 0, signature q 1]

/-- The terminal machine's witness is exactly the one read from the two
    lanes of its Pure4 view. The input leaf digest is opened by the B header. -/
theorem packed_witness (x : Lvm6.Hdr) (q32 : Stack) :
    witOfB x q32 = children x.c' (leafStmt x.h x.n.toNat) (retain (viewB q32)) := by
  rw [retain_children]
  simp only [witOfB, children, childB0, childB1, decode6_wsB0_eq, decode6_wsB1_eq,
    sigB0_eq_sigOfQ4, sigB1_eq_sigOfQ4]

/-- Replacing the right-hand leaf statement by its opening and retaining
    the previous digest preserves the exact stream statement. -/
theorem statement {vk c : Digest} {pi : Proof}
    (header : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c pi = true)
    (mode : u64At pi 8 = 2) (root : Digest)
    (leaf : digestAt pi 24 = leafStmt root (2 ^ 17)) :
    c = nodeStmt (digestAt pi 56) (leafStmt root (2 ^ 17)) := by
  simp [hdrOkWith4, mode, leaf] at header
  exact header.2.2

end Packed674.Unary.Handoff

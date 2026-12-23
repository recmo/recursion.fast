import UnifiedProjections
import UnifiedSelectFrame

namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

/-- Selection reads the requested digest and A directly from the input.
    If A and B coincide the comparison selects the node witness. -/
theorem output_sem (c : Digest) (π : Proof) (L : Log) (h : Header)
    (read : parse π = some h) (sz : π.size = proofSize) (member : c = h.A ∨ c = h.B)
    (s : St) (q : Stack) (hs : Inv s.M) (empty : s.o = #[]) (space : 2^36 ≤ s.M.size)
    (stored : Stores s q) :
    let w := witnessOf (nodeHeader h) q
    decodeWit (semXIR (extractorInput c π L).toArray output s).o.toList =
      Joint.project h.A h.B c w.toChildren.wit (.leaf w.xs) := by
  intro w
  set I := (extractorInput c π L).toArray
  have cmp := on_tape c π L s hs h read
  obtain ⟨inv,o,z,cols⟩ := select_preserves I s q hs stored
  have wire : h.wire = π := by
    unfold parse at read
    split_ifs at read
    cases Option.some.inj read
    rfl
  have lo : (nodeHeader h).c' = readDigestAt π 104 := by simp [nodeHeader,wire]
  have hi : (nodeHeader h).h = readDigestAt π 136 := by simp [nodeHeader,wire]
  have big : 2^36 ≤ (semXIR I selectA s).M.size := by rw [z]; exact space
  rw [output,semXIR_seq,semXIR_ite]
  by_cases left : c = h.A
  · rw [ite_eq_right (cmp.mpr left), Joint.project, ite_eq_left left]
    have t0 := tape_header c π L 104 (by decide) (by rw [sz]; decide)
    have t1 := tape_header c π L 136 (by decide) (by rw [sz]; decide)
    rw [← lo] at t0
    rw [← hi] at t1
    have n := node_sem I (nodeHeader h).c' (nodeHeader h).h t0 t1 q (semXIR I selectA s) inv (o.trans empty) big cols
    dsimp only [w,witnessOf,Children.wit,childrenOf,region,Bool.false_eq_true,↓reduceIte]
    rw [show region 21 false q = q from rfl]
    exact n
  · have right := member.resolve_left left
    have zero := not_ne_iff.mp (mt cmp.mp left)
    rw [ite_eq_left zero,Joint.project,ite_eq_right left,ite_eq_left right]
    dsimp only [w,witnessOf]
    exact leaf_sem I (semXIR I selectA s) q inv (o.trans empty) big cols

end Packed674.Unified.Machine

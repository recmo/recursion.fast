import PackedBEEPAuthSlices
import PackedBEEPChallenge

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

variable {L : Log} {k : Fin 3} {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {c t : Cursor} {ps : List Nat} {rows out : Array Packed674.Sample}

def rowInputs (x : Position k → Word) (cs : Array (FE2 × FE2)) :
    List Nat → ByteArray → Array Packed674.Sample → Array Packed674.Sample
  | [],_,rs => rs
  | p::rest,v,rs =>
      let point := if hp : p < domainSize k then (x ⟨p,hp⟩).toNat else 0
      rowInputs x cs rest (v.extract 256 (256+rest.length*256)) (collect (tree k) cs point (v.extract 0 256) rs)

theorem early_row {x : Nat} {row : ByteArray} (early : (l == .last) = false)
    (h : readRow l cs poly x c = some (row,t)) : row = c.pi.extract c.k (c.k+256) := by
  simp only [Wire.readRow,early,Bool.false_eq_true,ite_false,guard,bind,Option.bind_eq_some_iff] at h
  split at h <;> simp_all

theorem row_slices (π : Proof) (p n : Nat) :
    let v := π.extract p (p+(n+1)*256)
    v.extract 0 256 = π.extract p (p+256) ∧ v.extract 256 (256+n*256) = π.extract (p+256) (p+256+n*256) := by
  dsimp only
  constructor
  · rw [ByteArray.extract_extract,Nat.add_zero,Nat.min_eq_left (by omega)]
  · rw [ByteArray.extract_extract]
    congr 1; omega

theorem rowInputs_eq (x : Position k → Word) (early : (tree k == .last) = false)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (ev : Evidence (tree k) root L cs poly ps c rows out) :
    rowInputs x cs ps (c.pi.extract c.k (c.k+ps.length*256)) rows = out := by
  induction ev with
  | done => rfl
  | @step p ps c rows out y row u read raw op rest ih =>
    have hp : p < domainSize k := lt_of_lt_of_eq op.1 (by fin_cases k <;> decide)
    have hy := consistent ⟨p,hp⟩ _ read
    have hr := early_row early raw
    have pos := (readRow_offsets raw).1
    rw [rowBytes,early,ite_eq_right (by decide : ¬ false = true)] at pos
    obtain ⟨a,b⟩ := row_slices c.pi c.k ps.length
    rw [rowInputs,List.length_cons,a,b,dite_eq_left hp,← hy,← hr]
    rw [(readRow_state raw).2,pos] at ih
    exact ih

end
end Packed674.Machine.Chain

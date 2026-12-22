import PackedExtChainRoute
import PackedDispatch

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {L : Log} {v : Proof} {p : Nat} {s : Digest}

theorem At.prev (a : At L v (p+1) s) :
    ∃ d, fmPrev (target v) zeroDL L p = some d ∧ (target v p d,s) ∈ L := by
  have h := a.answer
  rw [fmPrev,fmAns_eq,Option.bind_eq_some_iff] at h
  obtain ⟨d,hd,found⟩ := h
  obtain ⟨⟨q,x⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp found
  have same := List.find?_some eq
  simp only [decide_eq_true_eq] at same
  change q = target v p d at same
  subst q
  exact ⟨d,hd,List.mem_of_find?_eq_some eq⟩

theorem size_target (v : Proof) (p : Nat) (s : Digest) :
    (digestBytes s ++ piece v (span p)).size ≤ queryCap := by
  have limit := (span_valid p).2.2
  have h : (digestBytes s).size = 32 := s.size_toArray
  rw [ByteArray.size_append,h,piece,ByteArray.size_extract]
  unfold queryCap
  omega

attribute [local irreducible] span
theorem At.history (a : At L v p s)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) :
    ∃ t, History L (target v p s) t ∧ t.length = p := by
  induction p generalizing s with
  | zero => exact False.elim (Nat.lt_irrefl _ a.pos)
  | succ p ih =>
    obtain ⟨d,prev,mem⟩ := a.prev
    rw [target,ite_eq_right (Nat.succ_ne_zero _)]
    cases p with
    | zero =>
      rw [target,ite_eq_left rfl] at mem
      exact ⟨_,.start mem ver (size_target v 1 s),rfl⟩
    | succ p =>
      obtain ⟨t,h,len⟩ := ih (s := d) ⟨a.unique,Nat.succ_pos _,prev⟩
      exact ⟨_,.next h mem (size_target v _ s),congrArg Nat.succ len⟩

theorem At.extends (a : At L v p s) (hp : 2 ≤ p)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (b : ByteArray) (cap : (digestBytes s ++ b).size ≤ queryCap) :
    ∃ t, History L (digestBytes s ++ b) t ∧ t.length = p := by
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨d,prev,mem⟩ := a.prev
    obtain ⟨t,h,len⟩ := At.history (p := p) (L := L) (v := v) (s := d)
      ⟨a.unique,by omega,prev⟩ ver
    exact ⟨_,.next h mem cap,congrArg Nat.succ len⟩

end Packed674.Machine.Chain

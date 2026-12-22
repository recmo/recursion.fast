import PackedHistoryTrail
import PackedExtChainView

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

def connected (xs : List Span) :=
  (xs.zip xs.tail).all fun (a,b) => a.1 + a.2 == b.1

theorem connected_schedule : connected schedule := by decide +kernel

theorem contiguous {i : Nat} (hi : i+1 < 336) :
    (span i).1 + (span i).2 = (span (i+1)).1 := by
  have bound : i+1 < schedule.length := by rw [lengths.2]; exact hi
  have left : i < schedule.length := by omega
  have right : i < schedule.tail.length := by rw [List.length_tail]; omega
  have mem : (span i,span (i+1)) ∈ schedule.zip schedule.tail := by
    refine List.mem_iff_getElem.mpr ⟨i,by rw [List.length_zip]; omega,?_⟩
    rw [List.getElem_zip,List.getElem_tail,span,span,List.getD_eq_getElem _ _ left,
      List.getD_eq_getElem _ _ bound]
  exact eq_of_beq (List.all_eq_true.mp connected_schedule _ mem)

theorem View.version {π front v : Proof} (view : View π front v) {vk c : Digest}
    (ok : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c
      (front.extract 0 840) = true) : (piece v (span 1)).data.getD 7 0 = 3 := by
  rw [show span 1 = (0,840) by rfl]
  change (v.extract 0 840).data.getD 7 0 = 3
  rw [view.header]
  have hs : 840 ≤ front.size := by rw [view.hf]; decide
  by_contra ne
  have bad := hdrOkWithM_ver Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c
    (front.extract 0 840) 840 (by decide) (by rw [ByteArray.size_extract]; omega) ne
  simp [ByteArray.extract_extract,ok] at bad

attribute [local irreducible] span
variable {L R : Log} {v w : Proof} {p q : Nat} {t : Log} {s d : Digest}
theorem Trail.prefix (a : Trail L v t p s) (b : Trail R w t q d)
    (i : Nat) (hi : i ≤ p) (bound : i < 336) :
    v.extract 0 (span i).1 = w.extract 0 (span i).1 := by
  induction i with
  | zero => rw [show span 0 = (0,0) by unfold span; rfl]; simp
  | succ i ih =>
    cases i with
    | zero => rw [show span 1 = (0,840) by unfold span; rfl]; simp
    | succ i =>
      have prev := ih (by omega) (by omega)
      have data := a.pieces b (i := i+1) (by omega) hi
      unfold piece at data
      have eq := congrArg₂ (fun x y : ByteArray => x ++ y) prev data
      rw [ByteArray.extract_append_extract,ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
        Nat.max_eq_right (Nat.le_add_right ..),contiguous bound] at eq
      exact eq

end Packed674.Machine.Chain

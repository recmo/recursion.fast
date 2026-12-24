import PackedHighGuard
import PackedExtLayout

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open LeanVM.Parameters Lvm6.Subfield32.Whir Polynomial Basis
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

-- Adapted from #901's message_lower for the packed normalized basis.

theorem message_lower (n j : Nat) (a : Nat → E2) (hb : n ≤ 2^64)
    (hj : j < n) (ha : a j ≠ 0) : j ≤ (message n a).natDegree := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : a n = 0
    · have h : j < n := by
        have : j ≠ n := fun e => ha (e.symm ▸ hz)
        omega
      rw [message,Finset.sum_range_succ,hz,map_zero,zero_mul,add_zero]
      exact ih (by omega) h
    · by_cases hn : n = 0
      · omega
      have deg : (C (a n) * (novel n).map (algebraMap K E2)).natDegree = n := by
        rw [natDegree_C_mul hz,natDegree_map,natDegree_novel (by omega)]
      have lt := message_lt (show 0 < n by omega) (by omega) a
      rw [message,Finset.sum_range_succ,natDegree_add_eq_right_of_natDegree_lt
        (by rw [deg]; exact lt),deg]
      omega


theorem HighBytes.degree {l : Fin 3} {π : Proof} {p : Array FE2} (h : HighBytes l π p)
    (guard : highGuard π = true) (lo : Nat → E2) :
    4 < (polynomial l lo (highE p)).natDegree := by
  let start := highCount l - 4
  have hb : highBlock π (highOffset l + 16*start) = true := by
    obtain ⟨⟨a,b⟩,c⟩ := (Bool.and_eq_true_iff.mp guard).imp_left Bool.and_eq_true_iff.mp
    unfold start
    fin_cases l
    · exact a
    · exact b
    · exact c
  obtain ⟨j,hj,nz⟩ := List.any_eq_true.mp hb
  have hj := List.mem_range.mp hj
  have nz := of_decide_eq_true nz
  have bounds : 4 ≤ highCount l ∧ 4 < lowCount l + start ∧ supplied l ≤ 2^64 := by
    unfold start; fin_cases l <;> decide
  have lt : start+j < highCount l := by unfold start; omega
  rw [polynomial_eq]
  refine lt_of_lt_of_le (show 4 < lowCount l + (start+j) by omega)
    (message_lower _ _ _ bounds.2.2 (by unfold supplied; omega) ?_)
  rw [messageInput,ite_eq_right (by omega),Nat.add_sub_cancel_left,← h.data _ lt]
  rw [show highOffset l + 16*(start+j) = highOffset l + 16*start + 16*j by omega]
  exact fun eq => nz (FE2.toE2_injective (eq.trans FE2.toE2_zero.symm))

end Packed674.Machine

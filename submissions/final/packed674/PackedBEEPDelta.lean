import PackedFoldRow

namespace Packed674.BEEP
open Lvm Lvm6 Lvm6.Whir Lvm6.Balanced LeanVM.Parameters LeanVM.Protocol.Whir
set_option maxHeartbeats 500000

theorem fold_delta (x : FK) (δ : E2) (cs : List (FE2 × FE2)) (m : Nat) (hc : cs.length = m)
    (a b : Array FE2) (ha : a.size = 2^m) (hb : b.size = 2^m)
    (h : ∀ i : Nat, i < 2^m → b[i]!.toE2 = a[i]!.toE2 + if i+1 = 2^m then δ else 0) :
    (cs.foldl (halve x) b)[0]!.toE2 = (cs.foldl (halve x) a)[0]!.toE2 + δ := by
  induction m generalizing a b cs with
  | zero =>
    rw [List.length_eq_zero_iff.mp hc]
    simpa using h 0 (by decide)
  | succ m ih =>
    cases cs with
    | nil => simp at hc
    | cons c cs =>
      rw [pow_succ] at ha hb h
      have asz : (halve x a c).size = 2^m := by simp [halve,ha]
      have bsz : (halve x b c).size = 2^m := by simp [halve,hb]
      refine ih cs (by simpa using hc) _ _ asz bsz ?_
      intro i hi
      rw [getElem!_pos (halve x b c) i (by rw [bsz]; exact hi),
          getElem!_pos (halve x a c) i (by rw [asz]; exact hi)]
      simp only [halve,Array.getElem_ofFn,FE2.toE2_add,FE2.fe2_mul_eq]
      simp only [h (2*i+1) (by omega),h (2*i) (by omega),ite_eq_right (by omega : 2*i+1 ≠ 2^m*2),
        show 2*i+1+1 = 2^m*2 ↔ i+1 = 2^m by omega]
      ring

end Packed674.BEEP

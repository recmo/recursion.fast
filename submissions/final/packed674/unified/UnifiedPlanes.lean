import UnifiedTypedWeight

namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6 Lvm6.K Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section

def planeTerm (y : Nat) (r : List E2) (k : Fin 32) (p : List E2) : E2 :=
  if h : isBit y then
    let j : Fin 32 := ⟨y/page-32, by have := (bit_range h).1; omega⟩
    invFrobE2 k.val (eqAtF r y) * tau32E2 j * eqAtF p (2*bitBase+y%page)
  else 0

def planeWeight (n : Nat) (r : List E2) (k : Fin 32) (p : List E2) :=
  ∑ y ∈ range n, planeTerm y r k p

theorem plane_ma (n : Nat) (r : List E2) (k : Fin 32) : IsMA 21 (planeWeight n r k) := by
  induction n with
  | zero => unfold planeWeight; simpa using isMA_const 0 21
  | succ n ih =>
    have ht : IsMA 21 (planeTerm n r k) := by
      unfold planeTerm
      by_cases h : isBit n
      · simp only [h, ↓reduceDIte]
        exact (isMA_eqAtF _ _).smul _
      · simp only [h, ↓reduceDIte]
        exact isMA_const 0 21
    unfold planeWeight at ih ⊢
    simpa only [sum_range_succ] using ih.add ht

theorem single_plane (q : Stack) (low : ∀ i < 2^21, q i ∈ Subfield32.low)
    (y : Nat) (r : List E2) :
    ∑ k : Fin 32, frobE2 k.val
      (∑ i ∈ range (2^21), planeTerm y r k (boolPt 21 i) * ofK2 (q i)) =
    eqAtF r y * algebraMap K E2 (bits q y) := by
  by_cases h : isBit y
  · let a := 2*bitBase+y%page
    let b : Fin 32 := ⟨y/page-32, by have := (bit_range h).1; omega⟩
    have ha : a < 2^21 := (bit_range h).2
    have hb : algebraMap K E2 (bits q y) = bitOf32 (q a) b := by
      simp only [bits, h, ↓reduceIte, bitOf32, a, b]
      rw [show (K.lane (q (2*bitBase+y%page))).toNat =
        (q (2*bitBase+y%page)).toBitVec.toNat from rfl]
      split <;> simp
    rw [hb, bitOf32_eq_tr32 (low a ha), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single a]
    · simp only [planeTerm, h, ↓reduceDIte, Ty.boolPt_eq_bitsF]
      rw [eqAtF_bitsF_lt ha ha, ite_eq_left rfl, mul_one, mul_assoc, frobE2_mul, frobE2_invFrobE2]
    · intro i hi hn
      simp only [planeTerm, h, ↓reduceDIte, Ty.boolPt_eq_bitsF]
      rw [eqAtF_bitsF_lt (mem_range.mp hi) ha, ite_eq_right (Ne.symm hn), mul_zero, zero_mul]
    · exact fun hn => absurd (mem_range.mpr ha) hn
  · simp [planeTerm, bits, h, frobE2_zero]

theorem plane_sum (q : Stack) (low : ∀ i < 2^21, q i ∈ Subfield32.low)
    (n : Nat) (r : List E2) :
    ∑ k : Fin 32, frobE2 k.val
      (∑ i : Fin (2^21), planeWeight n r k (boolPt 21 i) * ofK2 (q i)) =
    atPoint n r (bits q) := by
  have e (k : Fin 32) :
      ∑ i : Fin (2^21), planeWeight n r k (boolPt 21 i) * ofK2 (q i) =
      ∑ y ∈ range n, ∑ i ∈ range (2^21), planeTerm y r k (boolPt 21 i) * ofK2 (q i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => planeWeight n r k (boolPt 21 i) * ofK2 (q i)) (2^21)]
    simp only [planeWeight, sum_mul]
    rw [sum_comm]
  simp only [e]
  simp_rw [frobE2_sum (range n)]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => single_plane q low y r

end
end Packed674.Unified.Terminal.Placement

import PackedFieldEvent

namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6 Lvm6.Balanced
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext Wire
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024
variable {n : Nat}

theorem vector_price (A : Finset (Draw (n+1))) (m : Nat)
    (bound : A.card * 2^139 ≤ m * (1895 * 2^256 * (2^256)^n)) :
    ∑ a, (vector A a).risk ≤ (m : ℝ≥0) * ε4_nn * 2^256 := by
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < (2^256)^n by positivity)
  have lim : (A.card : ℝ≥0) * 2^139 ≤ (m : ℝ≥0) * (1895 * 2^256 * (2^256)^n) := by
    exact_mod_cast bound
  rw [vector_mass,show ε4_nn = (1895:ℝ≥0)/2^139 by
    rw [← NNReal.coe_inj]; unfold ε4_nn; push_cast; norm_num [epsIBNum4_120],
    ← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simpa only [mul_assoc] using lim

theorem vector_cost {L : Log} {q : ByteArray} (quiet : Quiet L q)
    (price : Nat) (bad : Finset (Fin (n+1) → E2))
    (bound : bad.card * 2^128 ≤ price * (2^128)^(n+1)) :
    Issued L q (fun a => (vector (fieldEvent price bad) a).risk) := by
  apply Issued.bounded quiet
  simpa only [Nat.cast_one,one_mul] using vector_price (fieldEvent price bad) 1
    (by rw [one_mul]; exact field_budget price bad bound)

theorem union_price {ι : Type} (C : Finset ι) (price : Nat)
    (bad : ι → Finset (Fin (n+1) → E2))
    (bound : ∀ i ∈ C, (bad i).card * 2^128 ≤ price * (2^128)^(n+1)) :
    ∑ a, (vector (C.biUnion fun i => fieldEvent price (bad i)) a).risk ≤
      (C.card : ℝ≥0) * ε4_nn * 2^256 := by
  apply vector_price
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  exact (sum_le_sum (fun i hi => field_budget price (bad i) (bound i hi))).trans
    (by rw [sum_const,smul_eq_mul])

theorem fields_escape {price : Nat} {bad : Finset (Fin (n+1) → E2)} {x : Draw (n+1)}
    {p : Plan} {L tail : Log} {q : ByteArray}
    (ne : L ≠ []) (clean : ¬FullBad ((L ++ [(q,x 0)]) ++ tail))
    (live : (book p ((L ++ [(q,x 0)]) ++ tail)).failed = false)
    (selected : p.issue L q = vector (fieldEvent price bad))
    (seen : Recorded ((L ++ [(q,x 0)]) ++ tail) q x) (paid : ticket (x 0) < fee price) :
    (fun i => fieldOf (x i)) ∉ bad := fun h =>
  vector_escape _ ne clean live selected seen (mem_filter.mpr ⟨mem_univ _,paid,h⟩)

end
end Packed674.Machine.Future

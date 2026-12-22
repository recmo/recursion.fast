import PackedBEEPExpand

namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

theorem expand_read (z : FE2) (skip n : Nat) (hn : skip+n ≤ 16) :
    (expand (factors z) skip n).size = 2^n ∧
    ∀ i < 2^n, (expand (factors z) skip n)[i]!.toE2 = atom z.toE2 (2^skip*i) := by
  induction n with
  | zero =>
    simp only [expand,List.range_zero,List.foldl_nil,Array.size_singleton,pow_zero]
    refine ⟨trivial,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    simp [atom_zero]
  | succ n ih =>
    obtain ⟨len,read⟩ := ih (by omega)
    let xs := expand (factors z) skip n
    let f := (factors z)[skip+n]!
    have ef : f.toE2 = factorVal z.toE2 (skip+n) := factors_spec z _ (by omega)
    have step : expand (factors z) skip (n+1) = stretch xs f xs.size := by
      simp only [expand,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,xs,f]
    change xs.size = 2^n at len
    change ∀ i < 2^n, xs[i]!.toE2 = _ at read
    obtain ⟨size,lo,hi⟩ := stretch_read xs f xs.size le_rfl
    rw [step,size,pow_succ,mul_two]
    refine ⟨by rw [len],fun i h => ?_⟩
    by_cases small : i < 2^n
    · rw [lo i (by omega),read i small]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show xs.size ≤ i by omega)
      have hj : j < 2^n := by omega
      rw [hi j (by omega),FE2.fe2_mul_eq,ef,read j hj,len,mul_add,← pow_add,
        atom_add _ (by omega) (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hj (by positivity))]

theorem evaluate_spec (z : FE2) (skip : Nat) (hs : skip+7 ≤ 16) (poly : Array FE2)
    (hp : 128 ≤ poly.size) :
    (evaluate7 (factors z) skip poly).toE2 =
      ∑ i ∈ Finset.range 128, poly[i]!.toE2 * atom z.toE2 (2^skip*i) := by
  obtain ⟨len,read⟩ := expand_read z skip 7 hs
  rw [evaluate_eq,zip_sum (· * ·) FE2.toE2 FE2.fe2_mul_eq _ _ 0 (by rw [Array.length_toList,len]; exact hp)]
  rw [FE2.toE2_zero,zero_add,Array.length_toList,len]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Array.getElem!_toList,read i (Finset.mem_range.mp hi),Nat.zero_add,mul_comm]

end Packed674.BEEP

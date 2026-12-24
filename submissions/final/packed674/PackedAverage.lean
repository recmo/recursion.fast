import PackedFutureTotal

namespace Packed674.Machine.Future
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

-- The assignment drawn here is shared by the tests and the list bound.
abbrev Family := Assignment keys → Plan

def average (p : Family) (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, capital (p (complete L u)) L) / Fintype.card (Assignment keys)

theorem reveal (p : Family) (sep : ∀ u, Separate (p u)) (L : Log) (q : ByteArray)
    (fresh : q ∉ L.map Prod.fst) (hq : q ∈ keys) :
    ∑ d : Digest, average p (L ++ [(q,d)]) ≤ average p L * 2^256 := by
  have none : answer L q = none := by
    apply List.find?_eq_none.mpr
    intro e he hm
    exact fresh (List.mem_map.mpr ⟨e,he,of_decide_eq_true hm⟩)
  let f := fun u : Assignment keys => capital (p (complete L u)) L
  have swap : (∑ d : Digest, ∑ u, f (Function.update u ⟨q,hq⟩ d)) =
      (∑ u, f u) * 2^256 := by
    rw [← swap_average ⟨q,hq⟩ f,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
  unfold average
  rw [← sum_div,div_mul_eq_mul_div,← swap]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine sum_le_sum fun d _ => sum_le_sum fun u _ => ?_
  rw [show complete (L ++ [(q,d)]) u = complete L (Function.update u ⟨q,hq⟩ d) from
    complete_fresh L u ⟨q,hq⟩ d none]
  exact sep _ L q d hq

theorem outside (p : Family) {L : Log} {q : ByteArray} (ne : L ≠ [])
    (valid : ¬FullBad L) (hq : q ∉ keys) :
    ∑ d : Digest, average p (L ++ [(q,d)]) ≤
      (average p L + if Quiet L q then ε4_nn else 0) * 2^256 := by
  let N := Fintype.card (Assignment keys)
  have hn : (N : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold average
  simp only [complete_other L _ _ hq]
  rw [← sum_div,sum_comm]
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun u _ =>
    capital_step (p (complete L u)) q ne valid)) zero_le)
  rw [← sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_right_comm,
    add_div,mul_div_cancel_left₀ _ hn]

attribute [local irreducible] Lvm6.Balanced.PackedTable.risk
theorem averaged_law (p : Family) (sep : ∀ u, Separate (p u)) :
    RemainingLaw Lvm6.Balanced.PackedTable.risk (average p) where
  empty := by
    unfold average
    rw [sum_eq_zero (fun u _ => show capital _ [] = 0 from by simp [capital,totalRisk,track,List.reverseRecOn]),zero_div]
  first := by
    intro q
    have single (d : Digest) : average p [(q,d)] = 0 := by
      have e (b : Plan) : track b [(q,d)] = [] := by simpa using track_add b [] q d
      unfold average
      rw [sum_eq_zero (fun u _ => show capital _ [(q,d)] = 0 from by simp only [capital,e,totalRisk,List.map_nil,List.sum_nil]),zero_div]
    simp [clean,single]
  step := by
    intro L q ne _ valid _ fresh
    apply le_trans (b := ∑ d : Digest, average p (L ++ [(q,d)]))
    · apply sum_le_sum
      intro d _
      unfold clean
      split <;> simp
    by_cases hq : q ∈ keys
    · exact (reveal p sep L q fresh hq).trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
    · exact outside p ne valid hq

end
end Packed674.Machine.Future

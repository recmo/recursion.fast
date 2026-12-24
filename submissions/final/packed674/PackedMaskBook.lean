import PackedMaskKS

namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit

abbrev Plans := ∀ u : Assignment keys, Fin (maskLimit u) → Future.Plan

namespace Plans

def funds (p : Plans) (u : Assignment keys) (L : Log) : ℝ≥0 :=
  ∑ i, Future.capital (p u i) L

def value (p : Plans) (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, funds p (complete L u) L) / Fintype.card (Assignment keys)

theorem funds_live (p : Plans) (u : Assignment keys) (L : Log) (h : funds p u L < 1)
    (i : Fin (maskLimit u)) : (Future.book (p u i) L).failed = false := by
  apply Future.total_live
  exact lt_of_le_of_lt (single_le_sum (f := fun i => Future.capital (p u i) L)
    (fun _ _ => zero_le) (mem_univ i)) h

theorem funds_step (p : Plans) (u : Assignment keys) {L : Log} {q : ByteArray}
    (ne : L ≠ []) (cleanL : ¬FullBad L) :
    ∑ d : Digest, funds p u (L ++ [(q,d)]) ≤
      (funds p u L + if Quiet L q then (maskLimit u : ℝ≥0) * ε4_nn else 0) * 2^256 := by
  unfold funds
  rw [sum_comm]
  apply (sum_le_sum (fun i _ => Future.capital_step (p u i) q ne cleanL)).trans
  rw [← sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  split <;> simp

theorem reveal (p : Plans) (sep : ∀ u i, Future.Separate (p u i)) (L : Log) (q : ByteArray)
    (fresh : q ∉ L.map Prod.fst) (hq : q ∈ keys) :
    ∑ d : Digest, value p (L ++ [(q,d)]) ≤ value p L * 2^256 := by
  have none : answer L q = none := by
    apply List.find?_eq_none.mpr
    intro e he hm
    exact fresh (List.mem_map.mpr ⟨e,he,of_decide_eq_true hm⟩)
  let f := fun u : Assignment keys => funds p (complete L u) L
  have swap : (∑ d : Digest, ∑ u, f (Function.update u ⟨q,hq⟩ d)) =
      (∑ u, f u) * 2^256 := by
    rw [← swap_average ⟨q,hq⟩ f,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
  unfold value
  rw [← sum_div,div_mul_eq_mul_div,← swap]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine sum_le_sum fun d _ => sum_le_sum fun u _ => ?_
  rw [show complete (L ++ [(q,d)]) u = complete L (Function.update u ⟨q,hq⟩ d) from
    complete_fresh L u ⟨q,hq⟩ d none]
  exact sum_le_sum fun i _ => sep _ i L q d hq

theorem outside (p : Plans) {L : Log} {q : ByteArray} (ne : L ≠ [])
    (valid : ¬FullBad L) (hq : q ∉ keys) :
    ∑ d : Digest, value p (L ++ [(q,d)]) ≤
      (value p L + if Quiet L q then maskRate L else 0) * 2^256 := by
  unfold value
  simp only [complete_other L _ _ hq]
  rw [← sum_div,sum_comm]
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun u _ =>
    funds_step p (complete L u) (q := q) ne valid)) zero_le)
  rw [← sum_mul,sum_add_distrib,mul_div_right_comm,add_div]
  by_cases h : Quiet L q
  · simp only [ite_eq_left h,maskRate,le_refl]
  · simp only [ite_eq_right h,sum_const_zero,zero_div,le_refl]

end Plans
end
end Packed674.Machine

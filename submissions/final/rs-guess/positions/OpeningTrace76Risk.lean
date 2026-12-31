import OpeningTrace76Variable

namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
set_option exponentiation.threshold 2048
attribute [local irreducible] keys maskLimit three projected

def marked : Finset (Completion []) :=
  univ.filter fun z =>
    Domain.Marked (iid 0 z.1) 24837 69000 80 ∨
    Domain.Marked (iid 1 z.2.1) 1555 6000 77 ∨
    Domain.Marked (iid 2 z.2.2) 100 590 76

-- The generated radius certificate must establish this inequality.
def ListPrice := marked.card * 2^280 ≤ 1309 * Fintype.card (Completion [])

def excluded := marked ∪ three [] (multiSetAt 16 0) (multiSetAt 16 1) (multiSetAt 16 2)

private theorem budget_scale {m r t : Nat} (a : m * 2^280 ≤ 1309 * t) (b : r * 2^272 ≤ 3*t) :
    (m+r)*2^264 ≤ 124*t := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:Nat)^16 by decide)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,← pow_add,Nat.mul_assoc r,← pow_add]
  have h := Nat.mul_le_mul_right (2^8) b
  rw [Nat.mul_assoc,← pow_add] at h
  refine (Nat.add_le_add a h).trans ?_
  rw [Nat.mul_right_comm 3,← Nat.add_mul,Nat.mul_right_comm 124]
  exact Nat.mul_le_mul_right _ (by decide)

private theorem repeated_price (r : Nat) :
    (three [] (multiSetAt r 0) (multiSetAt r 1) (multiSetAt r 2)).card * 2^(17*r) ≤
    3 * Fintype.card (Completion []) :=
  three_scale r [] _ _ _ (multi_count r 0) (multi_count r 1) (multi_count r 2)


private theorem union_bound {α : Type} [DecidableEq α] (a b : Finset α) (t : Nat)
    (pa : a.card * 2^280 ≤ 1309*t) (pb : b.card * 2^(17*16) ≤ 3*t) :
    (a ∪ b).card * 2^264 ≤ 124*t :=
  (Nat.mul_le_mul_right _ (card_union_le a b)).trans (budget_scale pa pb)

theorem joint (price : marked.card * 2^280 ≤ 1309 * Fintype.card (Completion [])) :
    (marked ∪ three [] (multiSetAt 16 0) (multiSetAt 16 1) (multiSetAt 16 2)).card * 2^264 ≤
      124 * Fintype.card (Completion []) :=
  union_bound marked (three [] (multiSetAt 16 0) (multiSetAt 16 1) (multiSetAt 16 2))
    (Fintype.card (Completion [])) price (repeated_price 16)

theorem clean_points {u : Assignment keys} (good : projected [] u ∉ excluded) :
    (¬ Domain.Marked (points u .first) 24837 69000 80) ∧
    (¬ Domain.Marked (points u .middle) 1555 6000 77) ∧
    (¬ Domain.Marked (points u .last) 100 590 76) ∧
    ∀ l, ¬ Repeats 16 (points u l) := by
  rw [excluded,mem_union,not_or] at good
  obtain ⟨hl,hr⟩ := good
  simp only [marked,mem_filter,mem_univ,true_and,not_or] at hl
  refine ⟨hl.1,hl.2.1,hl.2.2,?_⟩
  intro l
  cases l
  · exact fewer 16 (u:=u) hr 0
  · exact fewer 16 (u:=u) hr 1
  · exact fewer 16 (u:=u) hr 2

private theorem initial_aux {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (s : Finset α)
    (h : s.card * 2^264 ≤ (124) * Fintype.card α) :
    (∑ z, if z ∈ s then (1:ℝ≥0) else 0) / Fintype.card α ≤ (124 : ℝ≥0) / 2^264 := by
  have hp : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,
    div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast h

def risk14 (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys,
    if projected [] (Table.complete L u) ∈ excluded then (1:ℝ≥0) else 0) /
    Fintype.card (Assignment keys)

theorem initial (price : ListPrice) : risk14 [] ≤ (124 : ℝ≥0) / 2^264 := by
  have eq (u : Assignment keys) : Table.complete [] u = u := by funext i; rfl
  simp only [risk14,eq]
  rw [uniform_projection [] (fun z => if z ∈ excluded then 1 else 0)]
  unfold excluded
  unfold ListPrice at price
  exact initial_aux (marked ∪ three [] (multiSetAt 16 0) (multiSetAt 16 1) (multiSetAt 16 2)) (joint price)

theorem step (L : Log) (q : ByteArray) (hf : q ∉ L.map Prod.fst) :
    (2^256 : ℝ≥0)⁻¹ * ∑ d : Digest, risk14 (L ++ [(q,d)]) = risk14 L := by
  unfold risk14
  rw [← Finset.sum_div,← mul_div_assoc]
  by_cases h : q ∈ keys
  · have fresh : answer L q = none := by
      apply List.find?_eq_none.mpr
      intro e he hm
      exact hf (List.mem_map.mpr ⟨e,he,of_decide_eq_true hm⟩)
    have eq (d : Digest) (u : Assignment keys) :
        Table.complete (L ++ [(q,d)]) u = Table.complete L (Function.update u ⟨q,h⟩ d) :=
      complete_fresh L u ⟨q,h⟩ d fresh
    simp only [eq]
    rw [swap_average (D := keys) ⟨q,h⟩ (fun u =>
      if projected [] (Table.complete L u) ∈ excluded then 1 else 0)]
  · simp only [complete_other L _ _ h,avg_const]


end
end Packed674.Opening76Domain

import RadiusGroupSum

/-- The first two inputs (support and frequency) occur only in the dual sum. -/
def RadiusSlotWord.Correction.input (c : RadiusSlotWord.Correction) := c.index + 2

namespace RadiusShorten.Grouped
open RadiusHistory RadiusSlotWord Finset
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)

def correctionTerms (C : List (ι → ℝ)) (cs : List Correction) :=
  cs.map fun c => (c.coefficient,(C[c.input]?).getD (fun _ => 0))

def adjust (C : List (ι → ℝ)) (word : ℕ) : Adjustment ι :=
  let slot := unpackSlot word
  let value := fun cs j => Band.combine (correctionTerms C cs) j / RadiusSlotWord.D
  ⟨slot.shape,slot.center/(RadiusSlotWord.D:ℝ),value slot.plus,value slot.minus⟩

theorem adjust_ok {C : List (ι → ℝ)} (ok : ∀ c ∈ C, avg P.p c ≤ 0) (word : ℕ) :
    (adjust C word).valid P := by
  have bound (cs : List Correction) :
      avg P.p (fun j => Band.combine (correctionTerms C cs) j / RadiusSlotWord.D) ≤ 0 := by
    simp only [avg,div_eq_mul_inv,← mul_assoc,← sum_mul]
    rw [← div_eq_mul_inv]
    apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
    apply Band.combine_nonpos
    intro t ht
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ht
    cases e : C[c.input]? with
    | none => simp [avg]
    | some x => exact ok x (List.mem_of_getElem? e)
  exact ⟨bound _,bound _⟩

variable {γ : Type} (pay : γ → ι → ℝ) (value : γ → ℝ)

def leaf (c : ι → ℝ) (terms : List γ) (j : ι) :=
  c j + (terms.map fun t => pay t j).sum

theorem leaf_lower (terms : List γ) (c : ι → ℝ)
    (bound : ∀ t ∈ terms, avg P.p (pay t) ≤ value t) :
    avg P.p (leaf pay c terms) ≤ avg P.p c + (terms.map value).sum := by
  have add (f g : ι → ℝ) : avg P.p (fun j => f j+g j) = avg P.p f + avg P.p g := by
    simp only [avg,mul_add,sum_add_distrib]
  unfold leaf
  rw [add]
  apply add_le_add le_rfl
  induction terms with
  | nil => simp [avg]
  | cons t ts ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp bound
    simp only [List.map_cons,List.sum_cons,add]
    exact add_le_add one (ih rest)

theorem leaf_positive (terms : List γ) (c : ι → ℝ)
    (bound : ∀ t ∈ terms, avg P.p (pay t) ≤ value t)
    (positive : ∀ j, 0 < P.y j → 0 < leaf pay c terms j) :
    0 < avg P.p c + (terms.map value).sum := by
  apply lt_of_lt_of_le _ (leaf_lower P pay value terms c bound)
  have ex : ∃ j, 0 < P.p j := by
    by_contra! h
    exact (by norm_num : ¬ (1:ℝ) ≤ 0)
      (P.pmass ▸ (sum_nonpos (s := univ) (fun i _ => h i)))
  have good (j) (hj : 0 < P.p j) : 0 < P.p j * leaf pay c terms j := by
    apply mul_pos hj
    apply positive
    exact lt_of_not_ge fun h => hj.not_ge
      (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg P.m))
  obtain ⟨j,hj⟩ := ex
  apply sum_pos' _ ⟨j,mem_univ _,good _ hj⟩
  intro i _
  rcases (P.ppos i).eq_or_lt with h|h
  · rw [← h,zero_mul]
  exact (good _ h).le

end
end RadiusShorten.Grouped
#print axioms RadiusShorten.Grouped.leaf_positive

import RadiusLaw

namespace RadiusShorten
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F A W ι : Type} [Field F] [AddCommGroup A] [Module F A]
  [AddCommGroup W] [Module F W] {k : ℕ}
  {E H : Finset ι} {pay : Finset ι → ℝ} {a : ℝ}

theorem ordinary_lower (sub : H ⊆ E) (c : ℕ) {o : ℝ} (ho : 0 ≤ o)
    (pos : ∀ J, 0 ≤ pay J)
    (ok : ∀ I ⊆ H, I.card = c → a ≤ pay I) :
    (H.powersetCard c).card * mask o c E.card * a ≤ (ordinaryDraw E o ho).expect pay := by
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  unfold Draw.expect
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show H.powersetCard c ⊆ E.powerset from
      fun _ h => mem_powerset.mpr (Subset.trans (mem_powersetCard.mp h).1 sub))
    (fun J _ _ => mul_nonneg ((ordinaryDraw E o ho).pos J) (pos J)))
  apply sum_le_sum
  intro I hi
  obtain ⟨inside,count⟩ := mem_powersetCard.mp hi
  change _ ≤ mask o I.card E.card * pay I
  rw [count]
  exact mul_le_mul_of_nonneg_left (ok I inside count) (by unfold mask; positivity)

theorem take_lower (sub : H ⊆ E) (c : ℕ) {o : ℝ} (ho : 0 ≤ o)
    (child : Finset ι → Draw E) (pos : ∀ J, 0 ≤ pay J)
    (f : Finset ι → ℝ)
    (ok : ∀ I ⊆ H, I.card = c → f I * a ≤ mask o c E.card * (child I).expect pay) :
    (∑ I ∈ H.powersetCard c, f I) * a ≤ (takeMask E o ho c child).expect pay := by
  rw [sum_mul]
  apply Draw.restrict_sum _ _ _ _ _ pos
  · intro I hi
    obtain ⟨inside,count⟩ := mem_powersetCard.mp hi
    exact mem_powersetCard.mpr ⟨Subset.trans inside sub,count⟩
  · intro I hi
    exact ok I (mem_powersetCard.mp hi).1 (mem_powersetCard.mp hi).2

variable (e : Evaluation F A W ι k)

def keeps (H E : Finset ι) (pay : Finset ι → ℝ) (a : ℝ) :=
  ∀ J ⊆ E, k ≤ J.card → solutions e.eqn J = solutions e.eqn H → a ≤ pay J

theorem left_lower (sub : H ⊆ E) (t d r : ℕ) (row : Aux)
    (pos : ∀ J, 0 ≤ pay J) (ok : keeps e H E pay a) :
    e.leftMass E H t d r row * a ≤ (leftDraw E k t d r row).expect pay := by
  apply take_lower sub k _ _ pos
  intro I inside count
  unfold basisTotal
  rw [← mul_sum,mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by unfold mask ratioGain; positivity)
  apply Draw.restrict_sum _ _ _ _ _ pos (filter_subset _ _)
  intro J hJ
  obtain ⟨hj,eq⟩ := mem_filter.mp hJ
  have within : I ∪ J ⊆ E :=
    union_subset (Subset.trans inside sub) (Subset.trans (mem_powerset.mp hj) sdiff_subset)
  rw [coin_expect within]
  have z : (0:ℝ) ≤ 1-1/2^15 := by norm_num
  exact mul_le_mul_of_nonneg_left (ok _ within
    (le_trans count.ge (card_le_card subset_union_left)) eq) (by unfold extensionMass; positivity)

variable [Fintype W] [Fintype A]

theorem right_lower (sub : H ⊆ E) (t d r : ℕ) (row : Aux)
    (pos : ∀ J, 0 ≤ pay J) (ok : keeps e H E pay a) :
    e.rightMass E H t d r row * a ≤ (e.rightDraw E t d r row).expect pay := by
  apply take_lower sub (k-row.j) _ _ pos
  intro I _ _
  let Y := winning e.eqn H (e.pool E row.gap I)
      (fun z => hits e.x (e.table z) E) row.bits
  have cmp : ∑ _ ∈ Y, 1/(Fintype.card A * (2:ℝ)^row.bits)*a ≤
      (paddedDraw E (e.pool E row.gap I) (fun z => hits e.x (e.table z) E) row.bits).expect pay := by
    apply Draw.restrict_sum _ _ _ _ _ pos (subset_univ Y)
    intro z hz
    obtain ⟨p,hp,eq⟩ := (mem_filter.mp hz).2
    have inside : hits e.x (e.table z.1) E p ⊆ E := filter_subset _ _
    rw [ticket_hit _ _ z hp inside]
    have listed := draw_mem hp
    have large : k+row.gap ≤ (hits e.x (e.table z.1) E p).card :=
      (mem_filter.mp listed).2.2
    exact mul_le_mul_of_nonneg_left (ok _ inside (by omega) eq) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left cmp (by unfold mask ratioGain; positivity))
  rw [sum_const,nsmul_eq_mul]
  unfold pathMass
  simp only [div_eq_mul_inv,one_mul,mul_assoc,Y]
  exact le_rfl

theorem mix_lower (rows : List Aux) {u v : ℝ} {l r l' r' : Aux → ℝ}
    (base : u*a ≤ v) (left : ∀ i, l i*a ≤ l' i) (right : ∀ i, r i*a ≤ r' i) :
    mixture u l r rows * a ≤ mixture v l' r' rows := by
  have cmp : (rows.map (fun i => l i+r i)).sum*a ≤ (rows.map (fun i => l' i+r' i)).sum := by
    induction rows with
    | nil => simp
    | cons i rows ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul,add_mul]
      exact add_le_add (add_le_add (left i) (right i)) ih
  unfold mixture
  rw [div_mul_eq_mul_div,add_mul]
  exact div_le_div_of_nonneg_right (add_le_add base cmp) (by norm_num)

theorem sampler_lower (sub : H ⊆ E) (rows : List Aux) (slots) (t d r Wd : ℕ)
    (pos : ∀ J, 0 ≤ pay J)
    (base : ∀ I ⊆ H, I.card = k → a ≤ pay I)
    (full : keeps e H E pay (((2:ℝ)^64/Wd)^(e.extra H)*a)) :
    e.mass H E rows t d r Wd * a ≤
      (e.sampler E rows slots t d r).expect pay := by
  unfold Evaluation.sampler Evaluation.mass
  rw [mix_expect]
  apply mix_lower
  · exact ordinary_lower sub k _ pos base
  · intro row
    rw [mul_assoc]
    exact left_lower e sub t d r row pos full
  · intro row
    rw [mul_assoc]
    exact right_lower e sub t d r row pos full

theorem sampler_low (sub : H ⊆ E) (rows : List Aux) (slots) (t d r : ℕ)
    (pos : ∀ J, 0 ≤ pay J) :
    mask ((r:ℝ)/d) H.card E.card * pay H / 64 ≤
      (e.sampler E rows slots t d r).expect pay := by
  unfold Evaluation.sampler
  rw [mix_expect]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans _ (le_add_of_nonneg_right (sum_bounds _
    (fun row => add_nonneg ((leftDraw E k t d r row).expect_nonneg pos)
      ((e.rightDraw E t d r row).expect_nonneg pos)) rows).1)
  exact single_le_sum (f := fun J => mask ((r:ℝ)/d) J.card E.card * pay J)
    (fun J _ => mul_nonneg (by unfold mask; positivity) (pos J)) (mem_powerset.mpr sub)
end
end RadiusShorten
#print axioms RadiusShorten.sampler_lower
#print axioms RadiusShorten.sampler_low

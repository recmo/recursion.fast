import RadiusPeak

namespace RadiusL2
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

/-- A threshold certifies optimality among every fractional selection.
Only a site at the threshold can have fractional weight. -/
structure Prefix (s : Finset ι) (w : ι → ℝ) (b : ℝ) where
  p : ι → ℝ
  t : ℝ
  pos : 0 < t
  bound : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1
  total : ∑ i ∈ s, w i * p i = b
  used : ∀ i ∈ s, 0 < p i → t ≤ w i
  free : ∀ i ∈ s, p i < 1 → w i ≤ t
  single : ∀ i ∈ s, 0 < p i → p i < 1 → ∀ j ∈ s, 0 < p j → p j < 1 → i = j

theorem greedy (s : Finset ι) (w : ι → ℝ) (b : ℝ) (hb : 0 < b)
    (cap : b ≤ ∑ i ∈ s, w i) : Nonempty (Prefix s w b) := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    have ne : s.Nonempty := by
      by_contra! h
      simp [h] at cap
      exact hb.not_ge cap
    obtain ⟨i,hi,top⟩ := s.exists_max_image w ne
    have wi : 0 < w i := by
      by_contra! h
      exact hb.not_ge (cap.trans (sum_nonpos fun j hj => (top j hj).trans h))
    by_cases small : b ≤ w i
    · refine ⟨⟨fun j => if j = i then b/w i else 0,w i,wi,?_,?_,?_,?_,?_⟩⟩
      · intro j _
        split
        · exact ⟨by positivity,(div_le_one wi).mpr small⟩
        · exact ⟨le_rfl,zero_le_one⟩
      · simp [mul_ite,hi]
        field_simp
      · intro j _ hj
        split at hj
        · subst j; exact le_rfl
        · exact (lt_irrefl _ hj).elim
      · exact fun j hj _ => top j hj
      · intro j _ hj _ k _ hk _
        split at hj <;> split at hk <;> simp_all
    have rest : b-w i ≤ ∑ j ∈ s.erase i, w j := by
      rw [sub_le_iff_le_add, sum_erase_add _ _ hi]
      exact cap
    obtain ⟨q⟩ := ih (s.erase i) (erase_ssubset hi) (b-w i) (by linarith) rest
    have level : q.t ≤ w i := by
      by_contra! h
      have z (j) (hj : j ∈ s.erase i) : w j * q.p j = 0 := by
        have np : ¬ 0 < q.p j := fun e => h.not_ge ((q.used j hj e).trans
          (top j (mem_of_mem_erase hj)))
        rw [le_antisymm (not_lt.mp np) (q.bound j hj).1,mul_zero]
      have hq := q.total
      rw [sum_eq_zero z] at hq
      linarith
    refine ⟨⟨fun j => if j = i then 1 else q.p j,q.t,q.pos,?_,?_,?_,?_,?_⟩⟩
    · intro j hj
      split
      · exact ⟨zero_le_one,le_rfl⟩
      · exact q.bound j (mem_erase.mpr ⟨by assumption,hj⟩)
    · rw [← sum_erase_add _ _ hi]
      have e := sum_congr (s₁:=s.erase i) (s₂:=s.erase i) (f:=fun j =>
        w j * (if j = i then (1:ℝ) else q.p j)) (g:=fun j => w j*q.p j) rfl
        (fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1])
      rw [e,q.total,ite_eq_left rfl,mul_one,sub_add_cancel]
    · intro j hj hp
      split at hp
      · subst j; exact level
      · exact q.used j (mem_erase.mpr ⟨by assumption,hj⟩) hp
    · intro j hj hp
      split at hp
      · exact (lt_irrefl _ hp).elim
      · exact q.free j (mem_erase.mpr ⟨by assumption,hj⟩) hp
    · intro j hj lj uj k hk lk uk
      have a : j ≠ i := by rintro rfl; simp at uj
      have c : k ≠ i := by rintro rfl; simp at uk
      simp only [a,c,↓reduceIte] at lj uj lk uk
      exact q.single j (mem_erase.mpr ⟨a,hj⟩) lj uj k (mem_erase.mpr ⟨c,hk⟩) lk uk

variable {s : Finset ι} {w : ι → ℝ} {b : ℝ}

theorem Prefix.minimal (P : Prefix s w b) (x : ι → ℝ)
    (box : ∀ i ∈ s, x i ∈ Set.Icc (0:ℝ) 1) (cover : b ≤ ∑ i ∈ s, w i*x i) :
    ∑ i ∈ s, P.p i ≤ ∑ i ∈ s, x i := by
  have h (i) (hi : i ∈ s) :
      w i*x i - w i*P.p i ≤ P.t*x i - P.t*P.p i := by
    rw [← mul_sub,← mul_sub]
    rcases le_total (x i) (P.p i) with e|e
    · by_cases pos : 0 < P.p i
      · exact mul_le_mul_of_nonpos_right (P.used i hi pos) (sub_nonpos.mpr e)
      · rw [le_antisymm e ((not_lt.mp pos).trans (box i hi).1),sub_self,mul_zero,mul_zero]
    · by_cases free : P.p i < 1
      · exact mul_le_mul_of_nonneg_right (P.free i hi free) (sub_nonneg.mpr e)
      · rw [le_antisymm e ((box i hi).2.trans (not_lt.mp free)),sub_self,mul_zero,mul_zero]
  have cost := sum_le_sum h
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,P.total] at cost
  exact (mul_le_mul_iff_right₀ P.pos).mp (sub_nonneg.mp ((sub_nonneg.mpr cover).trans cost))

end
end RadiusL2
#print axioms RadiusL2.greedy
#print axioms RadiusL2.Prefix.minimal

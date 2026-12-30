import RadiusL2Select

namespace RadiusL2.Selection
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype ι] {s : α → Finset ι} {b : ℝ} (P : Selection s b)

def c (u : α) := count s P.chosen.p u

theorem total : ∑ u ∈ P.A, P.c u = P.A.card*b := by
  unfold c
  rw [← swap]
  exact P.chosen.total

theorem c0 (u : α) : 0 ≤ P.c u :=
  sum_nonneg fun j _ => (P.chosen.bound j (mem_univ _)).1

theorem fourth (hb : 0 < b) (T : Finset α) (sub : T ⊆ P.A) :
    ∃ z : ℝ, 0 ≤ z ∧ ∑ u ∈ T, P.c u = T.card*z ∧
      T.card*z^4 ≤ P.A.card*b^4 := by
  by_cases ne : T.Nonempty
  · have tn : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr ne
    let z := (∑ u ∈ T, P.c u)/(T.card:ℝ)
    have z0 : 0 ≤ z := div_nonneg (sum_nonneg (fun u _ => P.c0 u)) tn.le
    have hz : ∑ u ∈ T, P.c u = T.card*z := by unfold z; field_simp
    refine ⟨z,z0,hz,?_⟩
    rcases le_or_gt z b with le|gt
    · exact mul_le_mul (by exact_mod_cast card_le_card sub)
        (pow_le_pow_left₀ z0 le _) (by positivity) (by positivity)
    have pz := hb.trans gt
    let x (j : ι) := b/z * P.chosen.p j
    have box (j : ι) : x j ∈ Set.Icc (0:ℝ) 1 := by
      have h := P.chosen.bound j (mem_univ _)
      exact ⟨mul_nonneg (by positivity) h.1,
        (mul_le_of_le_one_left h.1 ((div_le_one pz).mpr gt.le)).trans h.2⟩
    have sum : ∑ u ∈ T, count s x u = T.card*b := by
      have e (u : α) : count s x u = b/z * P.c u := by simp only [x,c,count,mul_sum]
      simp_rw [e]
      rw [← mul_sum,hz]
      field_simp
    have w : width x = b/z * width P.chosen.p := by simp only [width,x,mul_sum]
    have comp := P.optimal T x box sum.ge
    rw [w,mul_pow,← mul_assoc,div_pow] at comp
    have wp := hb.trans_le (width_ge P.ne P.chosen)
    have h := (mul_le_mul_iff_left₀ (pow_pos wp 4)).mp comp
    rw [← mul_div_assoc] at h
    exact (le_div_iff₀ (pow_pos pz 4)).mp h
  · refine ⟨0,le_rfl,?_⟩
    simp [not_nonempty_iff_eq_empty.mp ne]
    positivity

theorem tangent (hb : 0 < b) (T : Finset α) (sub : T ⊆ P.A) {h : ℝ} (hh : 0 < h) :
    256*h^3 * ((∑ u ∈ T, P.c u) - T.card*h) ≤ 27*P.A.card*b^4 := by
  obtain ⟨z,hz,eq,cap⟩ := P.fourth hb T sub
  have t : 256*h^3*(z-h) ≤ 27*z^4 := by
    have e : 0 ≤ (3*z-4*h)^2*(3*z^2+8*z*h+16*h^2) := by positivity
    linarith only [e]
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) T.card),cap]

theorem minimum (hb : 0 < b) (u : α) (hu : u ∈ P.A) : 3*b/4 ≤ P.c u := by
  have le := P.tangent hb _ (erase_subset u P.A) (show 0 < 3*b/4 by positivity)
  have size : 1 ≤ P.A.card := card_pos.mpr P.ne
  rw [sum_erase_eq_sub hu,P.total,card_erase_of_mem hu,Nat.cast_sub size,Nat.cast_one] at le
  apply (mul_le_mul_iff_right₀ (pow_pos hb 3)).mp
  linarith only [le]

theorem excess (hb : 0 < b) {h : ℝ} (hh : 0 < h) :
    256*h^3 * (∑ u ∈ P.A, max 0 (P.c u-h)) ≤ 27*P.A.card*b^4 := by
  let T := P.A.filter fun u => h < P.c u
  have sum : (∑ u ∈ P.A, max 0 (P.c u-h)) = ∑ u ∈ T, (P.c u-h) := by
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro u _
    split
    · exact max_eq_right (by linarith)
    · exact max_eq_left (by linarith)
  rw [sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  exact P.tangent hb T (filter_subset _ _) hh

end
end RadiusL2.Selection
#print axioms RadiusL2.Selection.minimum
#print axioms RadiusL2.Selection.excess

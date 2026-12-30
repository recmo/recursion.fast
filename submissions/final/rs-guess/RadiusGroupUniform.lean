import RadiusGroupLines

namespace RadiusCollect
open RadiusHistory RadiusChord RadiusShorten.Grouped Finset
noncomputable section

def firstRate (l h : ℝ) (j : ℕ) := h*(1-l)^j
def nextRate (l h : ℝ) (j r : ℕ) :=
  if j+r < 2 then 0 else h*(1-l)^(j-1)*(1+((j-1:ℕ)+1:ℝ)*h)

variable {l h : ℝ} (d : Data) (ok : Admissible d) (lo : l ≤ d.y) (hi : d.y ≤ h)
include ok lo hi

theorem uniform_one (j r : ℕ) :
    (∑ i : Fin r, rate d * spread (d.one (j+1+i.val))) ≤
      firstRate l h j * ∑ i : Fin r, d.one (j+1+i.val) := by
  have a := sub_nonneg.mpr ok.2.1
  have b := ok.1.trans hi
  refine (one_history d ok j r).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact mul_le_mul hi (pow_le_pow_left₀ a (sub_le_sub_left lo _) j) (by positivity) b
  · exact sum_nonneg fun i _ => (tails d ok _).1.trans (tails d ok _).2.1

theorem uniform_two (j r : ℕ) :
    (∑ i : Fin r, rate d * spread (d.two (j+1+i.val))) ≤
      nextRate l h j r * ∑ i : Fin r, d.two (j+1+i.val) := by
  have a := sub_nonneg.mpr ok.2.1
  have b := ok.1.trans hi
  have p := ok.1
  unfold nextRate
  split
  · rw [zero_mul]
    apply sum_nonpos
    intro i _
    rw [show j+1+i.val = 1 by omega]
    simp [Data.two,Data.one,spread]
  · have c := a.trans (sub_le_sub_left lo 1)
    refine (two_history d ok j r).trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun i _ => (tails d ok _).1))
    exact mul_le_mul (mul_le_mul hi (pow_le_pow_left₀ a (sub_le_sub_left lo _) _)
      (by positivity) b) (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hi
      (by positivity))) (by positivity) (by positivity)

omit ok lo hi in
theorem history_mix {κ : Type} [Fintype κ] {u : κ → ℝ} {a b k t price : ℝ}
    (hk : 0 ≤ k) (hist : ∑ i, price * spread (u i) ≤ k * ∑ i, u i)
    (bound : ∑ i, u i ≤ mix t a b) :
    ∑ i, price * spread (u i) ≤ mix t (k*a) (k*b) := by
  apply (hist.trans (mul_le_mul_of_nonneg_left bound hk)).trans
  unfold mix
  exact le_of_eq (by ring)

end
end RadiusCollect
#print axioms RadiusCollect.uniform_two

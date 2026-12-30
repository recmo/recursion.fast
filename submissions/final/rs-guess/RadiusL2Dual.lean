import RadiusL2Trim

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Law
noncomputable section

def mix (p out pre : ℝ) := (1-p)*out + p*pre

def adjust (dual fee cap y p : ℝ) :=
  dual*((590/2752512)*(1/y)-1) + fee*(p/y-cap*target/590)

theorem mix_adjust (dual fee cap y p : ℝ) :
    mix p (adjust dual fee cap y 0) (adjust dual fee cap y 1) =
      adjust dual fee cap y p := by
  unfold mix adjust
  ring

namespace Selection
variable {α ι : Type} [Fintype ι] {s : α → Finset ι} (P : Selection s target)

theorem dual_bound (n : Fintype.card ι = 2752512) (size : ∀ a, (s a).card = 590)
    {dual fee cap : ℝ} (hd : 0 ≤ dual) (hf : 0 ≤ fee)
    (hw : fee = 0 ∨ width P.chosen.p ≤ cap*target) :
    avg P.inc (fun i => adjust dual fee cap (P.y i) (P.chosen.p i)) ≤ 0 := by
  have inv := P.inverse (fun _ => 1) (fun _ => zero_le_one)
  simp only [width,sum_const,card_univ,n,nsmul_eq_mul,mul_one,Nat.cast_ofNat] at inv
  have d : (590/2752512)*avg P.inc (fun i => 1/P.y i)-1 ≤ 0 := by
    linarith only [inv]
  unfold adjust
  rw [avg_add,avg_mul,avg_mul,avg_sub,avg_mul,avg_sub,
    avg_one (P.inc_mass size),avg_one (P.inc_mass size)]
  apply add_nonpos (mul_nonpos_of_nonneg_of_nonpos hd d)
  rcases hw with e|h
  · rw [e,zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos hf
  exact sub_nonpos.mpr ((P.inverse _ (fun j => (P.chosen.bound j (mem_univ _)).1)).trans
    (div_le_div_of_nonneg_right h (by norm_num)))

theorem mix_mean (size : ∀ a, (s a).card = 590) (out pre : ℝ) :
    avg P.inc (fun j => mix (P.chosen.p j) out pre) = mix (target/590) out pre := by
  have eq (p : ℝ) : mix p out pre = (pre-out)*p+out := by unfold mix; ring
  simp only [eq,affine (P.inc_mass size),P.prefix_mass]

theorem reduce (n : Fintype.card ι = 2752512) (size : ∀ a, (s a).card = 590)
    {dual fee cap l h out pre : ℝ} (hd : 0 ≤ dual) (hf : 0 ≤ fee)
    (hw : fee = 0 ∨ width P.chosen.p ≤ cap*target)
    (hl : l ≤ P.θ) (hh : P.θ ≤ h) (score : ℝ → ℝ → ℝ)
    (cold : ∀ y, 0 < y → y ≤ h → out ≤ score y 0 + adjust dual fee cap y 0)
    (hot : ∀ y, l ≤ y → 0 < y → y ≤ 1 → pre ≤ score y 1 + adjust dual fee cap y 1)
    (margin : 0 < mix (target/590) out pre) :
    0 < avg P.inc (fun i => mix (P.chosen.p i) (score (P.y i) 0) (score (P.y i) 1)) := by
  rw [← P.mix_mean size] at margin
  apply lt_of_lt_of_le margin
  apply le_trans _ (add_le_of_nonpos_right (P.dual_bound n size hd hf hw))
  rw [← avg_add]
  apply sum_le_sum
  intro i _
  rcases (P.freq i).1.eq_or_lt with zero|pos
  · simp [inc,← zero]
  apply mul_le_mul_of_nonneg_left _ (P.inc_pos i)
  have hp := P.chosen.bound i (mem_univ _)
  have a : (1-P.chosen.p i)*out ≤ (1-P.chosen.p i)*
      (score (P.y i) 0 + adjust dual fee cap (P.y i) 0) := by
    rcases hp.2.eq_or_lt with e|e
    · simp [e]
    exact mul_le_mul_of_nonneg_left (cold _ pos ((P.free i e).trans hh)) (sub_nonneg.mpr hp.2)
  have b : P.chosen.p i*pre ≤ P.chosen.p i*
      (score (P.y i) 1 + adjust dual fee cap (P.y i) 1) := by
    rcases hp.1.eq_or_lt with e|e
    · simp [← e]
    exact mul_le_mul_of_nonneg_left (hot _ (hl.trans (P.used i e)) pos (P.freq i).2) hp.1
  dsimp only
  rw [← mix_adjust]
  unfold mix
  linarith only [a,b]

end Selection
end
end RadiusL2
#print axioms RadiusL2.Selection.reduce

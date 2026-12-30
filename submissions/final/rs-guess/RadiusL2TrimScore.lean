import RadiusL2Late

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion RadiusCollect
noncomputable section

def trimPay {ι : Type} [Fintype ι] (b c r : ℝ) (xs : History ι) :=
  pay (fun _ => star b c) xs + r*earned latePrice 101 xs

def trimSite (n : ℕ) (b c r err : ℝ) (l h d : ℕ → ℝ) (y p : ℝ) :=
  starGain b c n y + r*y*∑ i ∈ range n, gain (nextHit i y) p (l i) (h i) err (d i)

theorem trim_zero (n : ℕ) (b c r err : ℝ) (l h d : ℕ → ℝ) :
    trimSite n b c r err l h d 0 0 = 0 := by
  simp [trimSite,starGain,multimean,nextHit,firstHit]

variable {α ι : Type} [Fintype ι] {s : α → Finset ι}

theorem trim_repair (size : ∀ a, (s a).card = 590) {b c r : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) (cap : c+2*b+r ≤ 132) (xs : List α) :
    trimPay b c r (xs.map s) - trimPay b c r (retain s xs) ≤ 132*590*(pairs xs:ℝ) := by
  have h := repair s size (by positivity : 0 ≤ c+2*b) xs (fun _ => star b c)
    (fun _ => Stable.star (by positivity) (by linarith) (by linarith))
  have g := mul_le_mul_of_nonneg_left
    ((late_loss (erases s xs)).trans (removed s size xs)) hr
  norm_num only [Nat.cast_ofNat] at g
  unfold trimPay
  linarith only [h,g,mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) (pairs xs))]

namespace Selection
variable [Fintype α] (P : Selection s target)

theorem trim_average (size : ∀ a, (s a).card = 590) {b c r N : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) (cap : c+2*b+r ≤ 132)
    (pos : 0 < N) (card : N ≤ P.A.card) (n : ℕ) (base : ℝ)
    (bound : ∀ xs : List α, xs.length = n → (∀ a ∈ xs, a ∈ P.A) →
        base + trimPay b c r (retain s xs) ≤ 280) :
    base + ((∑ j, starGain b c n (P.y j)) + r*(590*∑ i ∈ range n,
      P.labels (fun a => iid P.weights i (fun xs => min (fraction (s:=s) a xs) ratio)))) ≤
        280 + 132*590*n.choose 2/N := by
  have cmp := P.support n
    (f := fun xs => 1*trimPay b c r (xs.map s)+base)
    (g := fun xs => 132*590*(pairs xs:ℝ)+280) (by
      intro xs len mem
      linarith only [trim_repair size hb hc hr cap xs,bound xs len mem])
  have e := iid_affine P.weights_mass n (fun xs => earned latePrice 101 (xs.map s)) r 0
  simp only [add_zero] at e
  rw [iid_affine P.weights_mass,iid_affine P.weights_mass,iid_pairs P.weights_mass,P.collision] at cmp
  unfold trimPay at cmp
  rw [iid_add,e,P.late_mean,P.site_pay] at cmp
  simp only [expected_star s P.weights_nn P.weights_mass,P.freq_eq,← mul_div_assoc,mul_one] at cmp
  have cmp' := div_le_div_of_nonneg_left (show 0 ≤ 132*590*(n.choose 2:ℝ) by positivity) pos card
  linarith only [cmp,cmp']

end Selection
end
end RadiusL2
#print axioms RadiusL2.Selection.trim_average

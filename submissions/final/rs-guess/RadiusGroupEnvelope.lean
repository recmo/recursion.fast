import RadiusGroupBinomial

namespace RadiusCollect
noncomputable section

def pairs (b : ℕ) := (b:ℝ)*(b-1:ℕ)
def capped (l v : ℝ) := if 0 < l then min v (1/l^2) else v

def E2 (l : ℝ) (f b : ℕ) := capped l (pairs b * (1-l)^(f-2) / 2)
def E3 (l h : ℝ) (f b : ℕ) :=
  capped l (min (pairs b/2) (pairs b*(b-2:ℕ)*h*(1-l)^(f-3)/6))

theorem cap_le {l x v w : ℝ} (lx : l ≤ x) (p : 0 ≤ w)
    (raw : w ≤ v) (prob : x^2*w ≤ 1) : w ≤ capped l v := by
  unfold capped
  split
  · rename_i hl
    refine le_min raw ((le_div_iff₀ (by positivity : 0 < l^2)).mpr ?_)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le lx 2) p).trans prob
  · exact raw

variable {l x h : ℝ} {f i b : ℕ}

theorem envelope (pl : 0 ≤ l) (lx : l ≤ x) (xh : x ≤ h) (qh : h ≤ 1)
    (fi : f ≤ i) (ib : i ≤ b) :
    (0 ≤ secondMass i x ∧ secondMass i x ≤ 2*E2 l f b) ∧
    (0 ≤ thirdMass i x ∧ thirdMass i x ≤ 6*E3 l h f b) := by
  have p := pl.trans lx
  have q := xh.trans qh
  have a := sub_nonneg.mpr q
  have m : pairs i ≤ pairs b :=
    mul_le_mul (by exact_mod_cast ib) (by exact_mod_cast Nat.sub_le_sub_right ib 1)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have tail (j : ℕ) : (1-x)^(i-j) ≤ (1-l)^(f-j) :=
    (pow_le_pow_left₀ a (sub_le_sub_left lx _) _).trans
      (pow_le_pow_of_le_one (a.trans (sub_le_sub_left lx _)) (sub_le_self _ pl)
        (Nat.sub_le_sub_right fi _))
  have sp : 0 ≤ secondMass i x := by unfold secondMass; positivity
  have tp : 0 ≤ thirdMass i x := by unfold thirdMass; positivity
  refine ⟨⟨sp,?_⟩,tp,?_⟩
  · have raw : secondMass i x ≤ pairs b*(1-l)^(f-2) :=
      mul_le_mul m (tail 2) (by positivity) (by unfold pairs; positivity)
    have u : secondMass i x/2 ≤ E2 l f b :=
      cap_le lx (by positivity) (by linarith only [raw])
        (by linarith only [second_cap p q i])
    linarith only [u]
  · have raw : thirdMass i x ≤ pairs b*(b-2:ℕ)*h*(1-l)^(f-3) := by
      have pn : 0 ≤ pairs b := by unfold pairs; positivity
      have hn := p.trans xh
      have ij : ((i-2:ℕ):ℝ) ≤ (b-2:ℕ) := by exact_mod_cast Nat.sub_le_sub_right ib 2
      exact mul_le_mul (mul_le_mul (mul_le_mul m ij (by positivity) pn) xh p
        (by positivity)) (tail 3) (by positivity) (by positivity)
    have pair : thirdMass i x ≤ pairs b := (third_pair p q i).trans m
    have u : thirdMass i x/6 ≤ E3 l h f b :=
      cap_le lx (by positivity) (le_min (by linarith only [pair,tp]) (by linarith only [raw]))
        (by linarith only [third_cap p q i])
    linarith only [u]

end
end RadiusCollect
#print axioms RadiusCollect.envelope

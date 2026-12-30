import RadiusL2Normalized

namespace RadiusL2
open Finset RadiusShorten
noncomputable section

structure Component where
  w : ℝ
  o : ℝ
  hw : 0 < w
  ho : 0 < o

namespace Component
variable {t : ℕ} (C : Component)

def mass (J : Finset (Fin t)) := C.w*mask C.o J.card t

theorem pos (J : Finset (Fin t)) : 0 < C.mass J := by
  have := C.ho
  exact mul_pos C.hw (by unfold mask; positivity)

theorem sum_mass (t : ℕ) : ∑ J : Finset (Fin t), C.mass J = C.w := by
  have h := Fintype.sum_pow_mul_eq_add_pow (Fin t) C.o 1
  simp only [one_pow,mul_one,Fintype.card_fin] at h
  have hp := C.ho
  unfold mass mask
  rw [← mul_sum,← Selection.sum_div,h,add_comm C.o,div_self (by positivity),mul_one]

def covers (t : ℕ) (a ρ : ℝ) (r : OptionRate) :=
  r.a ≤ bits ρ + bits C.o ∧
  r.b ≤ bits C.w - bits a - t*bits (1+C.o) - bits ρ

theorem sufficient (P : Stars t) {r : OptionRate}
    (h : C.covers t P.a P.ρ r) (sub : ∀ J, C.mass J ≤ P.mass J) :
    P.Costs r := by
  intro J hj
  have low := (bits_le (C.pos J) (P.pos J)).mpr (sub J)
  have ho := C.ho
  have hm : 0 < mask C.o J.card t := by unfold mask; positivity
  rw [mass,bits_mul C.hw hm,bits_mask ho] at low
  linarith only [low,h.2,mul_le_mul_of_nonneg_right h.1 (Nat.cast_nonneg (α:=ℝ) J.card)]

end Component

namespace Stars

variable {t : ℕ}

def ofComponents (B : PairPrior t) (ρ fee : ℝ) (one : 1 ≤ ρ) (positive : 0 < fee)
    (C : Fin 3 → Component) (cap : B.a + t.choose 2*B.b + ∑ i, (C i).w ≤ 1) : Stars t where
  toPairPrior := B
  ρ := ρ
  fee := fee
  one := one
  positive := positive
  mass := fun J => ∑ i, (C i).mass J
  pos := fun J => sum_pos (fun i _ => (C i).pos J) univ_nonempty
  budget := by
    rw [sum_comm]
    simp_rw [Component.sum_mass]
    exact cap

theorem covers {B : PairPrior t} {ρ fee : ℝ} {one : 1 ≤ ρ} {positive : 0 < fee}
    {C : Fin 3 → Component} {cap : B.a + t.choose 2*B.b + ∑ i, (C i).w ≤ 1}
    {r : OptionRate} (i : Fin 3) (h : (C i).covers t B.a ρ r) :
    (ofComponents B ρ fee one positive C cap).Costs r := by
  apply (C i).sufficient _ h
  intro J
  exact single_le_sum (f:=fun a => (C a).mass J)
    (fun a _ => ((C a).pos J).le) (mem_univ i)

end Stars
end
end RadiusL2
#print axioms RadiusL2.Stars.covers

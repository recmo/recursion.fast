import RadiusPairResult
import RadiusAuxCash

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
noncomputable section

structure Term where
  offer : Offer
  fee : ℤ

namespace Term
variable (u : Term) (c b δ d : ℕ)

def trial : Trial :=
  ⟨u.offer.t,↑(u.offer.r*S:ℕ),↑(u.offer.v*S:ℕ),↑(u.offer.j*S:ℕ),
    (u.fee:ℝ)*S/M,0⟩

def fixed : ℤ :=
  u.fee - (u.offer.j:ℤ)*δ - (u.offer.j:ℤ)*((u.offer.t:ℤ)-c)*d

def coeff : ℤ :=
  if u.offer.t = c then 0 else
    (u.offer.j:ℤ)*(((u.offer.t:ℤ)-c)*S-Crossing.ticks S c b)

theorem split (a : ℝ) :
    (M:ℝ)*u.trial.pairCash a (δ/(M:ℝ)) (d/(M:ℝ)) S c b =
    (S:ℝ)*u.fixed c δ d + (u.coeff c b:ℝ)*M*a := by
  by_cases eq : u.offer.t = c
  · simp [Trial.pairCash,trial,coeff,fixed,eq,M,S]
    ring
  · simp only [Trial.pairCash,trial,coeff,fixed,eq,ite_false]
    push_cast
    norm_num [M,S,eq]
    ring
end Term

structure Weights where
  p : ℕ
  y : ℕ
  h : ℕ
  l : ℕ

def Weights.dual (v : Weights) : Cell.Dual :=
  ⟨↑(v.p*S^2:ℕ),↑(v.y*S^2:ℕ),↑(v.h*S^2:ℕ),↑(v.l*S^2:ℕ),
    Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩

def Weights.coeff (v : Weights) : ℤ := ((v.l:ℤ)-v.y-v.h)*S^2

variable {β : Type} (I : Finset β) (u : β → Term) (v : Weights) (k m c b δ d : ℕ)

def joint (C F : ℤ) (k m : ℕ) : ℤ :=
  S*F + (C*M*k)/(m:ℤ)

theorem bound_cash (hm : 0 < m) :
    (↑(joint (v.coeff + ∑ i ∈ I, (u i).coeff c b)
      (∑ i ∈ I, (u i).fixed c δ d) k m):ℝ)/M ≤
    (∑ i ∈ I, (u i).trial.pairCash (k/(m:ℝ)) (δ/(M:ℝ)) (d/(M:ℝ)) S c b) +
      (v.dual.l-v.dual.y-v.dual.h)*(k/(m:ℝ)) := by
  have eq := sum_congr (s₁ := I) rfl fun i _ => (u i).split c b δ d (k/(m:ℝ))
  rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul,← mul_sum] at eq
  apply (div_le_iff₀ pos).mpr
  rw [joint,Int.cast_add]
  apply le_trans (add_le_add le_rfl (Floor.divide (by positivity)))
  unfold Weights.coeff Weights.dual
  push_cast
  simp only [div_eq_mul_inv] at eq ⊢
  linarith only [eq]

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.bound_cash

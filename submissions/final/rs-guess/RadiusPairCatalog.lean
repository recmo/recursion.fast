import RadiusPairCash
import Mathlib.Algebra.BigOperators.Fin

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
noncomputable section

def Term.early (u : Term) (c b : ℕ) :=
  if u.offer.t = c then 0 else u.offer.j * Crossing.ticks S c b

theorem Term.early_eq (u : Term) (c b : ℕ) :
    (u.early c b:ℝ) = u.trial.bonus S c b := by
  by_cases eq : u.offer.t = c
  · simp [early,trial,Trial.bonus,eq]
  · simp [early,trial,Trial.bonus,eq,S]
    ring

variable (us : List Term) (v : Weights) (k m n c b δ d : ℕ)

theorem catalog_sum {α : Type} [AddCommMonoid α] (f : Term → α) :
    (us.map f).sum = ∑ i : Fin us.length, f (us.get i) := by
  rw [← List.sum_ofFn]
  change _ = (List.ofFn (f ∘ us.get)).sum
  rw [← List.map_ofFn,List.ofFn_get]

def funds := joint (v.coeff + (us.map fun u => u.coeff c b).sum)
  (us.map fun u => u.fixed c δ d).sum k m

def catalogRow : Row :=
  let cash := funds us v k m c b δ d
  ⟨c,b,v.p*S^2*(m*M^4/n),v.p*S^2,v.y*S^2,
    v.h*S^2+(us.map fun u => u.early c b).sum,v.l*S^2,
    cash.toNat,(-cash).toNat,(us.map fun u => u.offer.j).sum,us.map Term.offer⟩

theorem catalog_matches (hm : 0 < m) (hn : 0 < n) (hc : 2 ≤ c) (hb : 2 ≤ b)
    (ht : ∀ u ∈ us, 2 ≤ u.offer.t) :
    Matches (catalogRow us v k m n c b δ d) univ
      (fun i => (us.get i).offer) (fun i => (us.get i).trial)
      v.dual (m/(n:ℝ)) (k/(m:ℝ)) (δ/(M:ℝ)) (d/(M:ℝ)) := by
  constructor
  · exact ⟨hc,hb⟩
  · exact fun i _ => ⟨ht _ (List.get_mem _ _),rfl,rfl,rfl,rfl⟩
  · intro f
    simp only [catalogRow,List.map_map]
    exact catalog_sum us (f ∘ Term.offer)
  · simp only [catalogRow,catalog_sum,Nat.cast_sum,sum_mul,Term.trial,Nat.cast_mul]
  · simp only [catalogRow,catalog_sum,Nat.cast_add,Nat.cast_sum,Weights.dual,Term.early_eq]
  · rfl
  · have le : (↑(m*M^4/n:ℕ):ℝ)*n ≤ (m:ℝ)*M^4 := by
      exact_mod_cast Nat.div_mul_le_self (m*M^4) n
    simp only [catalogRow,Weights.dual,Nat.cast_mul,Nat.cast_pow]
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ (v.p:ℝ)*(↑S^2) by positivity)]
  · rfl
  · rfl
  · have split (a : ℤ) : (a.toNat:ℝ)-(-a).toNat = a := by
      have h : (a.toNat:ℤ)-(-a).toNat = a := by omega
      exact_mod_cast h
    simp only [catalogRow,split,funds,catalog_sum]
    exact bound_cash univ us.get v k m c b δ d hm

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.catalog_matches

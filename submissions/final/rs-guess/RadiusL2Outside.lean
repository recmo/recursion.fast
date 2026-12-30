import RadiusL2Pick

namespace RadiusL2.PairPrior
open Finset RadiusShorten
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {t : ℕ} (P : PairPrior t)
variable {V F : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

def patterns (S : Finset ι) := Prior.pi fun i => P.localLaw (i ∈ S)

variable (V) in
def test {S : Finset ι} {H : Fin t → Finset ι} (sub : ∀ a, H a ⊆ S)
    (ρ fee : ℝ) (pat : ι → Finset (Fin t)) (x : ι → F) :=
  let A := P.frame S H sub pat
  reward 101 (S.card-101) A.D (A.occurs V 101) ρ fee x

variable {S : Finset ι} {H : Fin t → Finset ι} (sub : ∀ a, H a ⊆ S)
    {ρ fee : ℝ} (one : 1 ≤ ρ) (positive : 0 < fee)
include one positive

theorem under (size : ∀ a, (H a).card = 101)
    (rate : (Fintype.card F : ℝ) = fee * ρ) :
    Under ∅ 0 1 ((P.patterns S).eval (P.test (F:=F) V sub ρ fee)) := by
  apply Prior.under
  intro pat _
  exact (P.frame S H sub pat).interpolation_test one positive rate S sub size

theorem nn (x : ι → F) : 0 ≤ (P.patterns S).eval (P.test V sub ρ fee) x :=
  Prior.nonneg _ (fun _ _ => reward_nn _ _ _ _ one positive _)

theorem outside {α : Type} {s : α → Finset ι} {xs : List α}
    (R : Record s xs t) {x : ι → F} {f : α → Fin 101 → V} (ok : Agrees x s f)
    (inside : ∀ a, H a ⊆ s (R.label a)) :
    (ρ^(S.card-101))⁻¹ *
      (∏ i, P.localMass (i ∈ S) (R.atSite i) (factor F 101 fee)) ≤
      (P.patterns S).eval (P.test V sub ρ fee) x := by
  let L := fun i => allowed (i ∈ S) (R.atSite i)
  let g := factor F 101 fee
  let w := fun i J => (P.localLaw (i ∈ S)).weight J * (if J = ∅ then 1 else g)
  change _ * (∏ i, ∑ J ∈ L i, w i J) ≤ _
  rw [Finset.prod_univ_sum L w,mul_sum]
  apply Prior.lower
  · intro pat h
    exact Fintype.mem_piFinset.mpr fun i => P.legal _ _ (Fintype.mem_piFinset.mp h i)
  · exact fun _ _ => reward_nn _ _ _ _ one positive _
  intro pat h
  have valid := Fintype.mem_piFinset.mp h
  have real := P.occurs R ok sub inside valid
  dsimp only [test,reward,indicator,patterns,Prior.pi,w,g]
  rw [ite_eq_left real, P.powers sub R.atSite valid,prod_mul_distrib]
  exact le_of_eq (by ring)

end
end RadiusL2.PairPrior
#print axioms RadiusL2.PairPrior.outside

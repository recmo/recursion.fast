import RadiusL2StarFrame

namespace RadiusL2.Stars
open Finset RadiusShorten
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {t : ℕ} (P : Stars t)
  {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

def patterns (ι : Type) [Fintype ι] := Prior.pi fun _ : ι => P.prior

variable (V) in
def branch (pat : ι → Choice t) (x : ι → F) :=
  let A := P.frame pat
  reward 101 (∑ j, freedom 101 A.outgoing j) A.D (A.occurs V 101) P.ρ P.fee x

variable (V) in
def experiment (x : ι → F) := (P.patterns ι).eval (P.branch V) x

theorem under (rate : (Fintype.card F : ℝ) = P.fee * P.ρ) :
    Under ∅ 0 1 (P.experiment (ι:=ι) (F:=F) V) := by
  apply Prior.under
  exact fun pat _ => (P.frame pat).rank_test P.one P.positive rate le_rfl

theorem branch_nn (pat : ι → Choice t) (x : ι → F) : 0 ≤ P.branch V pat x :=
  reward_nn _ _ _ _ P.one P.positive _

theorem experiment_nn (x : ι → F) : 0 ≤ P.experiment V x :=
  Prior.nonneg _ (fun pat _ => P.branch_nn pat x)

def gain (g : ℝ) (a : Choice t) :=
  P.prior.weight a * (if testSet a = ∅ then 1 else g) * P.ρ^((mask a).card-1)

def localMass (g : ℝ) (inside : Prop) (J : Finset (Fin t)) :=
  ∑ a ∈ good inside J, P.gain g a

theorem prod_gain (pat : ι → Choice t) (g : ℝ) :
    (∏ i, P.gain g (pat i)) =
    (P.patterns ι).weight pat * g^(P.frame pat).D.card *
      P.ρ^(∑ i, ((mask (pat i)).card-1)) := by
  simp only [gain,prod_mul_distrib,← prod_pow_eq_pow_sum,patterns,Prior.pi,frame]
  rw [← prod_const,prod_filter]
  simp

variable {α : Type} {s : α → Finset ι} {xs : List α} (R : Record s xs t)
    (S : Finset ι)

def debit := (t-1)*101 + ∑ j, excess s S (R.label j)

theorem lower {x : ι → F} {f : α → Fin 101 → V} (ok : Agrees x s f) :
    (P.ρ^(debit R S))⁻¹ *
      (∏ i, P.localMass (factor F 101 P.fee) (i ∈ S) (R.atSite i)) ≤
      P.experiment V x := by
  let L := fun i => good (i ∈ S) (R.atSite i)
  unfold localMass experiment
  rw [Finset.prod_univ_sum L (fun _ => P.gain (factor F 101 P.fee)),mul_sum]
  have sub : Fintype.piFinset L ⊆ (P.patterns ι).options :=
    fun pat h => Fintype.mem_piFinset.mpr fun i => P.legal _ _ (Fintype.mem_piFinset.mp h i)
  apply Prior.lower _ sub (fun pat _ => P.branch_nn pat x)
  intro pat h
  have valid := Fintype.mem_piFinset.mp h
  have occ := P.occurs R valid ok
  have dim := P.dimension R valid
  dsimp only [branch,reward,indicator]
  rw [ite_eq_left occ,mul_one,P.prod_gain]
  have hp := zero_lt_one.trans_le P.one
  have e := pow_le_pow_right₀ P.one dim
  rw [pow_add] at e
  have w := ((P.patterns ι).pos _ (sub h)).le
  have p := P.positive
  have g : 0 < factor F 101 P.fee := by unfold factor; positivity
  unfold debit
  field_simp
  linarith only [mul_le_mul_of_nonneg_left e w]

end
end RadiusL2.Stars
#print axioms RadiusL2.Stars.lower

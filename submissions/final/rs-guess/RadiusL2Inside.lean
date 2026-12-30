import RadiusL2Outside

namespace RadiusL2
open Finset RadiusShorten
open scoped Classical
noncomputable section

structure Interpolation (t : ℕ) extends PairPrior t where
  q : ℝ
  g : ℝ
  q0 : 0 < q
  q1 : q < 1
  g0 : 0 < g
  g1 : g < 1
  ρ : ℝ
  fee : ℝ
  one : 1 ≤ ρ
  positive : 0 < fee

namespace Interpolation
variable {ι : Type} [Fintype ι] {t : ℕ} (P : Interpolation t)
variable {V F : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

def draws (S : Finset ι) := Prior.pi fun _ : Fin t => Prior.bernoulli S P.q P.q0 P.q1
def domainLaw (ι : Type) [Fintype ι] := Prior.bernoulli (univ : Finset ι) P.g P.g0 P.g1

variable (V) in
def run (S : Finset ι) (H : Fin t → Finset ι) (x : ι → F) :=
  if e : (∀ a, H a ⊆ S) ∧ (∀ a, (H a).card = 101) then
    (P.patterns S).eval (P.test V e.1 P.ρ P.fee) x
  else 0

variable (V) in
def experiment (x : ι → F) :=
  (P.domainLaw ι).eval (fun S => (P.draws S).eval (P.run V S)) x

theorem run_nn (S : Finset ι) (H : Fin t → Finset ι) (x : ι → F) :
    0 ≤ P.run V S H x := by
  unfold run
  split
  · exact P.nn _ P.one P.positive x
  exact le_rfl

theorem experiment_nn (x : ι → F) : 0 ≤ P.experiment V x :=
  Prior.nonneg _ (fun S _ => Prior.nonneg _ (fun H _ => P.run_nn S H x))

theorem under (rate : (Fintype.card F : ℝ) = P.fee * P.ρ) :
    Under ∅ 0 1 (P.experiment (ι:=ι) (F:=F) V) := by
  apply Prior.under
  intro S _
  apply Prior.under
  intro H _
  unfold run
  split
  · rename_i h
    exact P.toPairPrior.under h.1 P.one P.positive h.2 rate
  exact Under.terminal fun _ => zero_le_one

def unit (j : ℕ) := P.q^101*(1-P.q)^(j-101)

variable {α : Type} {s : α → Finset ι} {xs : List α}

def subtotal (F : Type) [Fintype F] (R : Record s xs t) (S : Finset ι) :=
  (P.ρ^(S.card-101))⁻¹ *
    (∏ i, P.localMass (i ∈ S) (R.atSite i) (factor F 101 P.fee))

theorem inside (R : Record s xs t) {x : ι → F} {f : α → Fin 101 → V}
    (ok : Agrees x s f) (S : Finset ι) :
    (∏ a, ((Record.choices s S 101 (R.label a)).card:ℝ)*P.unit S.card) *
      P.subtotal F R S ≤ (P.draws S).eval (P.run V S) x := by
  let C := fun a => Record.choices s S 101 (R.label a)
  have e (a) : ((C a).card:ℝ)*P.unit S.card = ∑ _ ∈ C a, P.unit S.card := by simp
  change (∏ a, ((C a).card:ℝ)*P.unit S.card)*_ ≤ _
  simp_rw [e]
  rw [Finset.prod_univ_sum C (fun _ _ => P.unit S.card),sum_mul]
  apply Prior.lower
  · intro H hh
    have choices := R.choices_ok (Fintype.mem_piFinset.mp hh)
    simp only [draws,Prior.pi,Prior.bernoulli,Fintype.mem_piFinset,mem_powerset]
    exact choices.2.1
  · exact fun H _ => P.run_nn S H x
  intro H hh
  obtain ⟨hit,sub,size⟩ := R.choices_ok (Fintype.mem_piFinset.mp hh)
  have rep : (P.draws S).weight H = ∏ _ : Fin t, P.unit S.card := by
    simp only [draws,Prior.pi,Prior.bernoulli,size,unit]
  rw [← rep,run,dite_eq_left (And.intro sub size)]
  have h := P.toPairPrior.outside sub P.one P.positive R ok hit
  apply mul_le_mul_of_nonneg_left h
  apply le_of_lt
  apply (P.draws S).pos
  simp only [draws,Prior.pi,Prior.bernoulli,Fintype.mem_piFinset,mem_powerset]
  exact sub

end Interpolation
end
end RadiusL2
#print axioms RadiusL2.Interpolation.inside

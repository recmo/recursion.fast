import RadiusScalar

namespace RadiusShorten
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F A ι : Type} [Field F] [AddCommGroup A] [Module F A] {k : ℕ}

local instance : FiniteDimensional F (degreeLT F k) :=
  Module.Finite.equiv (degreeLTEquiv F k).symm

abbrev Space (F A : Type) [Field F] [AddCommGroup A] [Module F A] (k : ℕ) :=
  Submodule F (A × degreeLT F k)

variable (old : ι → A →ₗ[F] degreeLT F k)

def tests (factor : ℝ) (next : Space F A k → (ι → F) → ℝ) :
    List ι → Space F A k → (ι → F) → ℝ
  | [], S, x => next S x
  | i::is, S, x =>
    if testable S (old i) then
      factor * tests factor next is (restrictAt S (row (old i)) (x i)) x
    else 0

variable {V : Type} [AddCommGroup V] [Module F V]

/-- Every scalar projection remains feasible along a matching history. -/
theorem tests_lower (liftOld : Dual F V → A) (a : Fin k → V)
    (b : ι → Fin k → V) (x : ι → F) (is : List ι) (S : Space F A k)
    (live : ∀ φ, liftSlot liftOld a φ ∈ S)
    (hits : ∀ i ∈ is, a ≠ b i ∧ vectorEval a (x i) = vectorEval (b i) (x i) ∧
      ∀ φ, old i (liftOld φ) = scalar φ (b i))
    {factor floor : ℝ} (pos : 0 ≤ factor) (next : Space F A k → (ι → F) → ℝ)
    (ok : ∀ T : Space F A k, (∀ φ, liftSlot liftOld a φ ∈ T) → floor ≤ next T x) :
    factor^is.length * floor ≤ tests old factor next is S x := by
  induction is generalizing S with
  | nil => simpa only [List.length_nil,pow_zero,one_mul,tests] using ok S live
  | cons i is ih =>
    obtain ⟨ne,hit,rep⟩ := hits i List.mem_cons_self
    have alive := survives liftOld (old i) ne rep live
    rw [tests,ite_eq_left alive,List.length_cons,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ih _ (preserve liftOld (old i) rep hit live)
        (fun j hj => hits j (List.mem_cons_of_mem _ hj))) pos

variable [Fintype F] [Fintype ι] [FiniteDimensional F A]

theorem tests_under {ρ fee : ℝ} (one : 1 ≤ ρ) (positive : 0 < fee)
    (rate : (Fintype.card F : ℝ) = fee * ρ)
    (next : Space F A k → (ι → F) → ℝ) (is : List ι) (seen : Finset ι)
    (nd : is.Nodup) (fresh : ∀ i ∈ is, i ∉ seen)
    (ok : ∀ (T : Space F A k) p, Under (seen ∪ is.toFinset) p (ρ ^ finrank F T) (next T))
    (S : Space F A k) (p : ι → F) :
    Under seen p (ρ ^ finrank F S)
      (tests old (Fintype.card F / ((k:ℝ)+fee)) next is S) := by
  induction is generalizing seen S p with
  | nil => simpa only [List.toFinset_nil,union_empty,tests] using ok S p
  | cons i is ih =>
    rw [List.nodup_cons] at nd
    have future (j : ι) (hj : j ∈ is) : j ∉ insert i seen := by
      rw [mem_insert,not_or]
      exact ⟨fun h => nd.1 (h ▸ hj),fresh j (List.mem_cons_of_mem _ hj)⟩
    rw [List.toFinset_cons,union_insert,← insert_union] at ok
    apply Under.pair (fresh i List.mem_cons_self) S (old i) one positive rate
      (fun z => tests old (Fintype.card F / ((k:ℝ)+fee)) next is (restrictAt S (row (old i)) z))
    intro z
    exact ih _ nd.2 future ok _ _

theorem Under.forget {c : ℝ} {pay : (ι → F) → ℝ} {seen exposed : Finset ι}
    (sub : seen ⊆ exposed) (ok : ∀ p, Under exposed p c pay) :
    ∀ p, Under seen p c pay := by
  suffices erase : ∀ (T : Finset ι), (∀ p, Under (seen ∪ T) p c pay) →
      ∀ p, Under seen p c pay by
    exact erase exposed (by rw [union_eq_right.mpr sub]; exact ok)
  intro T
  induction T using Finset.induction_on with
  | empty => rw [union_empty]; exact id
  | @insert i T _ ih =>
    rw [union_insert]
    intro all
    apply ih
    intro p
    by_cases h : i ∈ seen ∪ T
    · rw [insert_eq_of_mem h] at all
      exact all p
    · exact Under.skip h (fun _ => pay) (fun _ => all _)

/-- First impose the selected late constraints and the skipped fresh equations.
Only then test the remaining fresh sites. -/
def run (ρ factor : ℝ) (I : Finset ι) (is : List ι)
    (next : Space F A k → (ι → F) → ℝ) (x : ι → F) : ℝ :=
  if Set.InjOn x I then
    let e := slot old x
    (ρ ^ e.extra I / ρ^(k-I.card)) *
      tests old factor next is (solutions e.eqn I) x
  else 0

omit [Fintype F] [Fintype ι] [FiniteDimensional F A] in
theorem slot_local {I : Finset ι} {x y : ι → F} (same : ∀ i ∈ I, x i = y i) :
    solutions (slot old x).eqn I = solutions (slot old y).eqn I := by
  ext w
  rw [mem_solutions,mem_solutions]
  exact forall_congr' fun i => forall_congr' fun hi => by
    change row (old i) (x i) w = 0 ↔ row (old i) (y i) w = 0
    rw [same i hi]

variable [Fintype A]

local instance : Fintype (degreeLT F k) :=
  Fintype.ofEquiv (Fin k → F) (degreeLTEquiv F k).symm.toEquiv

theorem run_under {ρ fee : ℝ} (one : 1 ≤ ρ) (positive : 0 < fee)
    (rate : (Fintype.card F : ℝ) = fee * ρ)
    (next : Space F A k → (ι → F) → ℝ)
    (I : Finset ι) (is : List ι) (seen exposed : Finset ι)
    (known : I ⊆ exposed) (sub : seen ⊆ exposed)
    (nd : is.Nodup) (fresh : ∀ i ∈ is, i ∉ exposed)
    (ok : ∀ (T : Space F A k) p, Under (exposed ∪ is.toFinset) p (ρ ^ finrank F T) (next T))
    (p : ι → F) :
    Under seen p (ρ ^ finrank F A)
      (run old ρ (Fintype.card F / ((k:ℝ)+fee)) I is next) := by
  apply Under.forget sub _ p
  intro y
  have same (x : ι → F) : ∀ i ∈ I, paste exposed y x i = y i :=
    fun i hi => ite_eq_left (known hi)
  have inj (x : ι → F) : Set.InjOn (paste exposed y x) I ↔ Set.InjOn y I := by
    unfold Set.InjOn
    exact forall_congr' fun i => forall_congr' fun hi =>
      forall_congr' fun j => forall_congr' fun hj => by rw [same x i hi,same x j hj]
  by_cases valid : Set.InjOn y I
  · have t := tests_under old one positive rate next is exposed nd fresh ok
      (solutions (slot old y).eqn I) y
    have pre := Under.prefix (slot old y) I valid one t
    unfold Under at pre ⊢
    have dims (x : ι → F) : (slot old (paste exposed y x)).extra I = (slot old y).extra I := by
      unfold Evaluation.extra
      rw [slot_local old (same x)]
    simpa only [run,inj,ite_eq_left valid,dims,slot_local old (same _)] using pre
  · have pos : 0 < ρ := lt_of_lt_of_le zero_lt_one one
    exact Under.terminal fun x => by rw [run,ite_eq_right (mt (inj x).mp valid)]; positivity

omit [Fintype F] [Fintype ι] [Fintype A] [FiniteDimensional F A] in
theorem run_lower (liftOld : Dual F V → A) (a : Fin k → V)
    (b : ι → Fin k → V) (x : ι → F) (is : List ι) (I : Finset ι)
    (distinct : Set.InjOn x I)
    (live : ∀ φ, liftSlot liftOld a φ ∈ solutions (slot old x).eqn I)
    (hits : ∀ i ∈ is, a ≠ b i ∧ vectorEval a (x i) = vectorEval (b i) (x i) ∧
      ∀ φ, old i (liftOld φ) = scalar φ (b i))
    {ρ factor floor : ℝ} (one : 1 ≤ ρ) (pos : 0 ≤ factor) (nonneg : 0 ≤ floor)
    (next : Space F A k → (ι → F) → ℝ)
    (ok : ∀ T : Space F A k, (∀ φ, liftSlot liftOld a φ ∈ T) → floor ≤ next T x)
    {delta : ℕ} (le : delta ≤ (slot old x).extra I) :
    (ρ^delta / ρ^(k-I.card)) * (factor^is.length * floor) ≤ run old ρ factor I is next x := by
  rw [run,ite_eq_left distinct]
  have h : 0 < ρ := lt_of_lt_of_le zero_lt_one one
  exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_right₀ one le) (by positivity))
    (tests_lower old liftOld a b x is _ live hits pos next ok) (by positivity) (by positivity)

end
end RadiusShorten
#print axioms RadiusShorten.run_under
#print axioms RadiusShorten.run_lower

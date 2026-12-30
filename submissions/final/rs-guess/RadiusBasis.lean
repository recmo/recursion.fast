import RadiusPaths
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RadiusShorten
open Finset Module
open scoped Classical
noncomputable section

variable {F W ι : Type} [Field F] [AddCommGroup W] [Module F W]
variable (f : ι → W →ₗ[F] F)

def solutions (I : Finset ι) : Submodule F W :=
  ⨅ i ∈ I, LinearMap.ker (f i)

theorem mem_solutions (I : Finset ι) (x : W) :
    x ∈ solutions f I ↔ ∀ i ∈ I, f i x = 0 := by
  simp [solutions,Submodule.mem_iInf]

theorem solutions_anti {I H : Finset ι} (sub : I ⊆ H) :
    solutions f H ≤ solutions f I := by
  intro x hx
  exact (mem_solutions f I x).mpr fun i hi => (mem_solutions f H x).mp hx i (sub hi)

variable [FiniteDimensional F W]

/-- Add only matches that strictly decrease the current solution space. -/
theorem extend {I H : Finset ι} (sub : I ⊆ H) :
    ∃ J ⊆ H, Disjoint I J ∧ solutions f (I ∪ J) = solutions f H ∧
      J.card + finrank F (solutions f H) ≤ finrank F (solutions f I) := by
  generalize he : finrank F (solutions f I) = n
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases done : solutions f I ≤ solutions f H
    · have eq := le_antisymm done (solutions_anti f sub)
      refine ⟨∅,empty_subset _,disjoint_empty_right _,?_,?_⟩
      · simpa only [union_empty] using eq
      · rw [card_empty,zero_add,← he,eq]
    obtain ⟨v,hv,fail⟩ : ∃ v ∈ solutions f I, v ∉ solutions f H := by
      by_contra! h
      exact done (fun _ hx => h _ hx)
    rw [mem_solutions] at fail
    push Not at fail
    obtain ⟨i,hi,neq⟩ := fail
    have out : i ∉ I := fun h => neq ((mem_solutions f I v).mp hv i h)
    have less : solutions f (insert i I) < solutions f I := by
      refine lt_of_le_not_ge (solutions_anti f (subset_insert _ _)) ?_
      intro le
      exact neq ((mem_solutions f (insert i I) v).mp (le hv) i (mem_insert_self _ _))
    have lt := Submodule.finrank_lt_finrank_of_lt less
    rw [he] at lt
    obtain ⟨J,subJ,dj,eq,size⟩ := ih _ lt (insert_subset hi sub) rfl
    refine ⟨insert i J,insert_subset hi subJ,?_,?_,?_⟩
    · rw [disjoint_insert_right]
      exact ⟨out,Disjoint.mono_left (subset_insert i I) dj⟩
    · rwa [union_insert,← insert_union]
    · have := card_insert_le i J
      omega

variable {A : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]

theorem extend_project {I H : Finset ι} (sub : I ⊆ H)
    (proj : solutions f I →ₗ[F] A) (inj : Function.Injective proj)
    {delta : ℕ} (dim : finrank F A = finrank F (solutions f H) + delta) :
    ∃ J ⊆ H, Disjoint I J ∧ solutions f (I ∪ J) = solutions f H ∧ J.card ≤ delta := by
  obtain ⟨J,s,d,e,h⟩ := extend f sub
  have := LinearMap.finrank_le_finrank_of_injective inj
  exact ⟨J,s,d,e,by omega⟩

/-- The probability of a particular set of extra sites, skipping n other sites. -/
def extensionMass (hits n : ℕ) : ℝ :=
  (1/(2:ℝ)^15)^hits * (1-1/(2:ℝ)^15)^n

theorem basis_price {n hits delta : ℕ} (hn : n ≤ 12582912) (le : hits ≤ delta)
    {q : ℝ} (hq : 0 ≤ q) :
    q / (2^555 * ((2:ℝ)^15)^delta) ≤ q * extensionMass hits n := by
  have monotone : extensionMass delta n ≤ extensionMass hits n := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num) n)
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) le
  apply le_trans _ (mul_le_mul_of_nonneg_left monotone hq)
  rw [div_le_iff₀ (by positivity),mul_assoc,← pow_mul,← pow_add,add_comm]
  exact le_trans (le_of_eq (mul_one q).symm)
    (mul_le_mul_of_nonneg_left (extension_price hn) hq)

theorem basis_path {I H E : Finset ι} (sub : I ⊆ H) (sites : H ⊆ E)
    (small : E.card ≤ 12582912)
    (proj : solutions f I →ₗ[F] A) (inj : Function.Injective proj)
    {delta : ℕ} (dim : finrank F A = finrank F (solutions f H) + delta)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ J ⊆ H, J ⊆ E \ I ∧ solutions f (I ∪ J) = solutions f H ∧
      q / (2^555 * ((2:ℝ)^15)^delta) ≤
        q * extensionMass J.card (E \ (I ∪ J)).card := by
  obtain ⟨J,s,d,e,h⟩ := extend_project f sub proj inj dim
  have hn := le_trans (card_le_card (sdiff_subset (s := E) (t := I ∪ J))) small
  exact ⟨J,s,fun i hi => mem_sdiff.mpr ⟨sites (s hi),fun hI => disjoint_left.mp d hI hi⟩,
    e,basis_price hn h hq⟩

omit [FiniteDimensional F W] in
theorem clean_kernel {H E : Finset ι} (sub : H ⊆ E) [Fintype F]
    [Fintype (solutions f H)] (v : solutions f H)
    (hv : v ∈ clean E (fun i => (f i).comp (solutions f H).subtype)) :
    solutions f (E.filter (fun i => f i v.val = 0)) = solutions f H := by
  apply le_antisymm
  · apply solutions_anti
    exact fun i hi => mem_filter.mpr ⟨sub hi,(mem_solutions f H v.val).mp v.property i hi⟩
  · intro x hx
    rw [mem_solutions]
    intro i hi
    obtain ⟨e,eq⟩ := mem_filter.mp hi
    have z := clean_match hv e eq
    exact DFunLike.congr_fun z (⟨x,hx⟩ : solutions f H)
end
end RadiusShorten
#print axioms RadiusShorten.basis_path
#print axioms RadiusShorten.clean_kernel

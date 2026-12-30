import RadiusTrial

namespace RadiusShorten
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F A ι : Type} [Field F] [AddCommGroup A] [Module F A] {k : ℕ}

def initialSites (k : ℕ) (J : Finset ι) (D : List ι) :=
  J ∪ (D.take (k-J.card)).toFinset

def testSites (k : ℕ) (J : Finset ι) (D : List ι) := D.drop (k-J.card)

theorem split_sites (k : ℕ) (J : Finset ι) (D : List ι)
    (nd : D.Nodup) (new : ∀ i ∈ D, i ∉ J) :
    (initialSites k J D).card = J.card + min (k-J.card) D.length ∧
    (testSites k J D).length = D.length - (k-J.card) := by
  let n := k-J.card
  have split : (D.take n ++ D.drop n).Nodup := by rwa [List.take_append_drop]
  have dis : Disjoint J (D.take n).toFinset := by
    refine disjoint_left.mpr ?_
    intro i hi hx
    exact new i (List.mem_of_mem_take (List.mem_toFinset.mp hx)) hi
  unfold initialSites testSites
  rw [card_union_of_disjoint dis,List.toFinset_card_of_nodup (List.nodup_append.mp split).1,
    List.length_take,List.length_drop]
  exact ⟨rfl,rfl⟩

theorem charges {k L : ℕ} (J : Finset ι) (D : List ι)
    (nd : D.Nodup) (new : ∀ i ∈ D, i ∉ J) (hits : min k J.card = min k L) :
    k-(initialSites k J D).card = k-min k (L+D.length) ∧
    (testSites k J D).length + min k (L+D.length) = D.length + min k L := by
  rw [(split_sites k J D nd new).1,(split_sites k J D nd new).2]
  omega

variable (old : ι → A →ₗ[F] degreeLT F k)

/-- Weights may use only the already exposed values. Histories remembering
the same late equations can be merged by summing their probabilities. -/
structure Law (F ι : Type) (seen : Finset ι) where
  weight : (ι → F) → Finset ι → ℝ
  pos : ∀ x J, 0 ≤ weight x J
  budget : ∀ x, ∑ J ∈ seen.powerset, weight x J ≤ 1
  past : ∀ x y, (∀ i ∈ seen, x i = y i) → ∀ J, weight x J = weight y J

def stage (ρ factor : ℝ) {seen : Finset ι} (law : Law F ι seen) (D : List ι)
    (next : Space F A k → (ι → F) → ℝ) (x : ι → F) :=
  ∑ J ∈ seen.powerset, law.weight x J *
    run old ρ factor (initialSites k J D) (testSites k J D) next x

theorem run_pos {ρ factor : ℝ} (pos : 0 ≤ ρ) (fee : 0 ≤ factor)
    {next : Space F A k → (ι → F) → ℝ} {x : ι → F} (ok : ∀ T, 0 ≤ next T x)
    (I : Finset ι) (is : List ι) : 0 ≤ run old ρ factor I is next x := by
  have tests_pos (l : List ι) (T : Space F A k) : 0 ≤ tests old factor next l T x := by
    induction l generalizing T with
    | nil => exact ok T
    | cons i l ih =>
      rw [tests]
      split
      · exact mul_nonneg fee (ih _)
      · exact le_rfl
  unfold run
  split
  · exact mul_nonneg (by positivity) (tests_pos _ _)
  · exact le_rfl

theorem stage_pos {ρ factor : ℝ} (pos : 0 ≤ ρ) (fee : 0 ≤ factor)
    {seen : Finset ι} (law : Law F ι seen) (D : List ι)
    (next : Space F A k → (ι → F) → ℝ) (x : ι → F)
    (ok : ∀ T, 0 ≤ next T x) : 0 ≤ stage old ρ factor law D next x := by
  apply sum_nonneg
  intro J _
  apply mul_nonneg (law.pos x J)
  exact run_pos old pos fee ok _ _

variable [Fintype F] [Fintype ι] [Fintype A] [FiniteDimensional F A]

theorem stage_under {ρ fee : ℝ} (one : 1 ≤ ρ) (positive : 0 < fee)
    (rate : (Fintype.card F : ℝ) = fee * ρ)
    {seen : Finset ι} (law : Law F ι seen) (D : List ι)
    (nd : D.Nodup) (new : ∀ i ∈ D, i ∉ seen)
    (next : Space F A k → (ι → F) → ℝ)
    (ok : ∀ (T : Space F A k) p, Under (seen ∪ D.toFinset) p (ρ ^ finrank F T) (next T))
    (p : ι → F) :
    Under seen p (ρ^finrank F A) (stage old ρ (Fintype.card F/((k:ℝ)+fee)) law D next) := by
  let factor := Fintype.card F/((k:ℝ)+fee)
  have pos : 0 < ρ := lt_of_lt_of_le zero_lt_one one
  apply Under.adapt p (fun _ => seen.powerset) law.weight
    (fun _ J => run old ρ factor (initialSites k J D) (testSites k J D) next)
    (by positivity) (fun J _ => law.pos p J) (law.budget p)
  · intro J mem
    let n := k-J.card
    have split : (D.take n ++ D.drop n).Nodup := by rwa [List.take_append_drop]
    obtain ⟨_,nd',dis⟩ := List.nodup_append.mp split
    let exposed := seen ∪ (D.take n).toFinset
    have known : initialSites k J D ⊆ exposed :=
      union_subset_union (mem_powerset.mp mem) (Subset.refl _)
    have fresh (i : ι) (hi : i ∈ D.drop n) : i ∉ exposed := by
      unfold exposed
      rw [mem_union,not_or]
      exact ⟨new i (List.mem_of_mem_drop hi),fun h => dis i (List.mem_toFinset.mp h) i hi rfl⟩
    have allSites : exposed ∪ (D.drop n).toFinset = seen ∪ D.toFinset := by
      unfold exposed
      rw [union_assoc,← List.toFinset_append,List.take_append_drop]
    apply run_under old one positive rate _ _ _ _ exposed known subset_union_left nd' fresh
    rw [allSites]
    exact ok
  · intro x
    unfold stage
    refine le_of_eq (sum_congr rfl ?_)
    intro J _
    rw [law.past (paste seen p x) p (fun _ hi => ite_eq_left hi) J]

end
end RadiusShorten
#print axioms RadiusShorten.stage_under
#print axioms RadiusShorten.charges

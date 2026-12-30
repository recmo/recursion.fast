import RadiusL2InterpRare

namespace RadiusL2
open Finset RadiusShorten
open scoped Classical
noncomputable section

abbrev Choice (t : ℕ) := Finset (Fin t) ⊕ Finset (Fin t)

structure Stars (t : ℕ) extends PairPrior t where
  ρ : ℝ
  fee : ℝ
  one : 1 ≤ ρ
  positive : 0 < fee
  mass : Finset (Fin t) → ℝ
  pos : ∀ J, 0 < mass J
  budget : a + t.choose 2*b + ∑ J, mass J ≤ 1

namespace Stars
variable {t : ℕ} (P : Stars t)

def prior : Prior (Choice t) where
  options := P.law.options.disjSum univ
  weight := Sum.elim P.law.weight P.mass
  pos := by
    rintro (a|a) h
    · exact P.law.pos a (by simpa using h)
    exact P.pos a
  mass := by
    rw [sum_disjSum]
    simp only [Sum.elim_inl,Sum.elim_inr]
    have eq (J : Finset (Fin t)) (h : J ∈ univ.powersetCard 2) : P.law.weight J = P.b := by
      have ne : J ≠ ∅ := by intro e; simp [e] at h
      simp [PairPrior.law,ne]
    change (∑ J ∈ insert ∅ (univ.powersetCard 2), P.law.weight J) + _ ≤ 1
    rw [sum_insert (by simp),sum_congr rfl eq,sum_const,nsmul_eq_mul,card_powersetCard]
    simpa [PairPrior.law] using P.budget

def mask : Choice t → Finset (Fin t)
  | .inl _ => ∅
  | .inr J => J

def testSet : Choice t → Finset (Fin t)
  | .inl J => J
  | .inr _ => ∅

def good (inside : Prop) (J : Finset (Fin t)) : Finset (Choice t) :=
  (PairPrior.allowed False J).disjSum (if inside ∧ 2 ≤ J.card then {J} else ∅)

theorem legal (inside : Prop) (J : Finset (Fin t)) : good inside J ⊆ P.prior.options := by
  rintro (A|A) h
  · have e := P.toPairPrior.legal False J
    simp only [prior,good,inl_mem_disjSum] at *
    simpa [PairPrior.localLaw] using e h
  simp [prior]

theorem good_mask {inside : Prop} {J : Finset (Fin t)} {a : Choice t}
    (h : a ∈ good inside J) (i : Fin t) (hi : i ∈ mask a) : inside ∧ i ∈ J := by
  cases a with
  | inl => simp [mask] at hi
  | inr A =>
    simp only [good,inr_mem_disjSum] at h
    split at h
    · rename_i hJ
      exact ⟨hJ.1,mem_singleton.mp h ▸ (show i ∈ A from hi)⟩
    simp at h

theorem good_pair {inside : Prop} {J : Finset (Fin t)} {a : Choice t}
    (h : a ∈ good inside J) (ne : testSet a ≠ ∅) :
    testSet a ⊆ J ∧ (testSet a).card = 2 := by
  cases a with
  | inr => exact (ne rfl).elim
  | inl A =>
    simp only [good,inl_mem_disjSum,PairPrior.allowed,false_or] at h
    split at h
    · exact (ne (mem_singleton.mp h)).elim
    exact mem_powersetCard.mp h

end Stars
end
end RadiusL2

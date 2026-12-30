import RadiusRun
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RadiusShorten
open Finset Module
open scoped Classical
noncomputable section

variable {F ι T : Type} [Fintype F] [Fintype ι]

theorem Under.adapt {seen : Finset ι} {c : ℝ} (p : ι → F)
    (options : (ι → F) → Finset T) (weight : (ι → F) → T → ℝ)
    (branch : (ι → F) → T → (ι → F) → ℝ)
    (pos : 0 ≤ c)
    (hw : ∀ t ∈ options p, 0 ≤ weight p t)
    (budget : ∑ t ∈ options p, weight p t ≤ 1)
    (ok : ∀ t ∈ options p, Under seen p c (branch p t))
    (pay : (ι → F) → ℝ)
    (uses : ∀ x, pay (paste seen p x) ≤
      ∑ t ∈ options p, weight p t * branch p t (paste seen p x)) :
    Under seen p c pay :=
  le_trans (sum_le_sum (fun x _ => uses x)) (Under.mix _ _ _ pos hw budget ok)

/-- Slot numbers start at zero. A second hit in slot i has i possible first hits. -/
abbrev FirstPair (t : ℕ) := Option (Σ i : Fin t, Fin i.val)

variable {t : ℕ}

def emptyMass (q : Fin t → ℝ) := 1 - ∑ i, (i.val:ℝ) * q i

def pairWeight (q : Fin t → ℝ) : FirstPair t → ℝ
  | none => emptyMass q
  | some ij => q ij.1

theorem pair_sum (q : Fin t → ℝ) : ∑ a, pairWeight q a = 1 := by
  rw [Fintype.sum_option,Fintype.sum_sigma]
  simp only [pairWeight,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,emptyMass]
  exact sub_add_cancel _ _

def patternWeight (q : Fin t → ℝ) (pat : ι → FirstPair t) :=
  ∏ i, pairWeight q (pat i)

theorem pattern_sum (q : Fin t → ℝ) :
    ∑ pat : ι → FirstPair t, patternWeight q pat = 1 := by
  unfold patternWeight
  rw [← Fintype.prod_sum (fun (_ : ι) (a : FirstPair t) => pairWeight q a)]
  simp only [pair_sum,prod_const_one]

theorem pattern_pos {q : Fin t → ℝ} (he : 0 ≤ emptyMass q)
    (hq : ∀ i, 0 ≤ q i) (pat : ι → FirstPair t) : 0 ≤ patternWeight q pat := by
  apply prod_nonneg
  intro i _
  cases pat i with
  | none => exact he
  | some ij => exact hq _

def trial (q : Fin t → ℝ) (runFor : (ι → FirstPair t) → (ι → F) → ℝ) (x : ι → F) :=
  ∑ pat, patternWeight q pat * runFor pat x

theorem trial_under {q : Fin t → ℝ} (he : 0 ≤ emptyMass q)
    (hq : ∀ i, 0 ≤ q i) (p : ι → F)
    (runFor : (ι → FirstPair t) → (ι → F) → ℝ)
    (ok : ∀ pat, Under ∅ p 1 (runFor pat)) :
    Under ∅ p 1 (trial q runFor) :=
  Under.mix univ (patternWeight q) runFor zero_le_one
    (fun pat _ => pattern_pos he hq pat) (pattern_sum q).le (fun pat _ => ok pat)

/-- The high-scoring pattern may depend on the entire realized domain. -/
theorem trial_exception {q : Fin t → ℝ} (he : 0 ≤ emptyMass q)
    (hq : ∀ i, 0 ≤ q i) (p : ι → F)
    (runFor : (ι → FirstPair t) → (ι → F) → ℝ)
    (pos : ∀ pat x, 0 ≤ runFor pat x)
    (ok : ∀ pat, Under ∅ p 1 (runFor pat)) (bad : Finset (ι → F))
    (large : ∀ x ∈ bad, ∃ pat, (2:ℝ)^280 ≤ patternWeight q pat * runFor pat x) :
    (bad.card : ℝ) * 2^280 ≤ Fintype.card (ι → F) := by
  have term (x : ι → F) (pat) (_ : pat ∈ univ) :=
    mul_nonneg (pattern_pos he hq pat) (pos pat x)
  apply (trial_under he hq p runFor ok).tail (fun x => sum_nonneg (term x))
  intro x hx
  obtain ⟨pat,hp⟩ := large x hx
  exact le_trans hp (single_le_sum (term x) (mem_univ pat))

theorem trial_union (terms : Finset T) (bad : T → Finset (ι → F))
    (bound : ∀ i ∈ terms, ((bad i).card : ℝ) * 2^280 ≤ Fintype.card (ι → F)) :
    ((terms.biUnion bad).card : ℝ) * 2^280 ≤ (terms.card : ℝ) * Fintype.card (ι → F) := by
  have h : ((terms.biUnion bad).card : ℝ) ≤ ∑ i ∈ terms, ((bad i).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := terms) (t := bad))
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^280))
  rw [sum_mul]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum bound

end
end RadiusShorten
#print axioms RadiusShorten.trial_exception
#print axioms RadiusShorten.trial_union

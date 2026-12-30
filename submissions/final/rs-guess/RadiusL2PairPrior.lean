import RadiusL2Prior

namespace RadiusL2
open Finset RadiusShorten
open scoped Classical
noncomputable section

structure PairPrior (t : ℕ) where
  ht : 0 < t
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  cap : a + t.choose 2*b ≤ 1

namespace PairPrior
variable {t : ℕ} (P : PairPrior t)

def law : Prior (Finset (Fin t)) where
  options := insert ∅ (univ.powersetCard 2)
  weight := fun A => if A = ∅ then P.a else P.b
  pos := fun _ _ => by split <;> first | exact P.ha | exact P.hb
  mass := by
    have ne (A : Finset (Fin t)) (h : A ∈ univ.powersetCard 2) : A ≠ ∅ :=
      card_pos.mp (by rw [(mem_powersetCard.mp h).2]; decide) |>.ne_empty
    rw [sum_insert (by simp),sum_congr rfl
      (show ∀ A ∈ (univ : Finset (Fin t)).powersetCard 2,
        (if A = ∅ then P.a else P.b) = P.b from fun A h => ite_eq_right (ne A h))]
    simpa [card_powersetCard] using P.cap

def blank (t : ℕ) : Prior (Finset (Fin t)) where
  options := {∅}
  weight := fun _ => 1
  pos := fun _ _ => zero_lt_one
  mass := by simp

def localLaw (inside : Prop) := if inside then blank t else P.law

def allowed (inside : Prop) (J : Finset (Fin t)) :=
  if inside ∨ J.card < 2 then ({∅} : Finset (Finset (Fin t))) else J.powersetCard 2

theorem legal (inside : Prop) (J : Finset (Fin t)) :
    allowed inside J ⊆ (P.localLaw inside).options := by
  by_cases h : inside
  · simp [allowed,h,localLaw,blank]
  simp only [localLaw,h,ite_false,allowed,false_or,law]
  split
  · simp
  intro A hA
  exact mem_insert_of_mem (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hA).2⟩)

def localMass (inside : Prop) (J : Finset (Fin t)) (g : ℝ) :=
  ∑ A ∈ allowed inside J, (P.localLaw inside).weight A*(if A = ∅ then 1 else g)

theorem local_eq (inside : Prop) (J : Finset (Fin t)) (g : ℝ) :
    P.localMass inside J g =
      if inside then 1 else if 2 ≤ J.card then J.card.choose 2*(P.b*g) else P.a := by
  by_cases h : inside
  · simp [localMass,localLaw,h,allowed,blank]
  by_cases e : 2 ≤ J.card
  · simp only [localMass,localLaw,h,ite_false,allowed,false_or,not_lt.mpr e,law,e,ite_true]
    have eq (A) (ha : A ∈ J.powersetCard 2) :
        (if A = ∅ then P.a else P.b)*(if A = ∅ then 1 else g) = P.b*g := by
      have ne : A ≠ ∅ := by
        intro a
        simp [a] at ha
      simp [ne]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,card_powersetCard]
  simp [localMass,localLaw,h,allowed,law,e,lt_of_not_ge e]

theorem local_pos (inside : Prop) (J : Finset (Fin t)) {g : ℝ} (hg : 0 < g) :
    0 < P.localMass inside J g := by
  rw [P.local_eq]
  split
  · exact zero_lt_one
  split
  · rename_i h
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos h)) (mul_pos P.hb hg)
  exact P.ha

end PairPrior
end
end RadiusL2

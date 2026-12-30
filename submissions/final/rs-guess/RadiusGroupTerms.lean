import RadiusGroupRound

namespace RadiusCollect
open RadiusHistory RadiusChord RadiusShorten.Grouped Finset
noncomputable section

variable (d : Data)

def Admissible := 0 ≤ d.y ∧ d.y ≤ 1 ∧ 0 ≤ d.eta

theorem two_step (n : ℕ) : d.two (n+1) = d.y*d.one n + (1-d.y)*d.two n := by
  cases n with
  | zero => simp [Data.two,Data.one]
  | succ n => simp only [Data.two,Data.one,Nat.succ_sub_one,Nat.cast_succ,pow_succ]; ring

theorem tails (ok : Admissible d) (n : ℕ) :
    0 ≤ d.two n ∧ d.two n ≤ d.one n ∧ d.one n ≤ 1 := by
  obtain ⟨hy,cap,_⟩ := ok
  have pos := sub_nonneg.mpr cap
  have bound (i : ℕ) : 0 ≤ d.one i := by
    exact sub_nonneg.mpr (pow_le_one₀ pos (sub_le_self _ hy))
  refine ⟨?_,sub_le_self _ (by positivity),sub_le_self _ (by positivity)⟩
  induction n with
  | zero => simp [Data.two,Data.one]
  | succ n ih =>
    rw [two_step]
    exact add_nonneg (mul_nonneg hy (bound _)) (mul_nonneg pos ih)

def debit {κ : Type} [Fintype κ] (u : κ → ℝ) (word : ℕ) :=
  let slot := RadiusSlotWord.unpackSlot word
  correction ((∑ i, u i)/Fintype.card κ) (slot.center/(D:ℝ))
    (d.dot slot.plus/D) (d.dot slot.minus/D)

def terms (s : Shape) (rows : List Row) (word count : ℕ) (w p b den : ℤ) :=
  let slot := RadiusSlotWord.unpackSlot word
  contribution (coefficients s rows slot.center slot.shape) w s.m count p b den

def evaluate {κ : Type} [Fintype κ] (u : κ → ℝ) (word : ℕ) (v : Terms) :=
  v.real (∑ i, u i) (variance u d.eta (d.y/(1-d.y))) ((debit d u word)^2)

theorem terms_le {κ : Type} [Fintype κ] (s : Shape) (rows : List Row)
    (u : κ → ℝ) (word : ℕ) (w p b den : ℤ) (hm : 0 < s.m)
    (hd : 0 < den) (ok : Admissible d) (bounds : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    evaluate d u word (terms s rows word (Fintype.card κ) w p b den) * den ≤
      w*s.m*(b*(∑ i, u i)+p*d.clip s rows word u) := by
  let slot := RadiusSlotWord.unpackSlot word
  have h := block w s.m p b den _ _ _ (d.dot slot.plus/D) (d.dot slot.minus/D) _ _
    (coefficients_ok s rows slot.center slot.shape hm) hd u ok.2.2
    (div_nonneg ok.1 (sub_nonneg.mpr ok.2.1)) bounds
  rw [Int.cast_natCast] at h
  exact h

end
end RadiusCollect
#print axioms RadiusCollect.terms_le

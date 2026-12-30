import RadiusL2Build

namespace RadiusL2.Plain
open Finset Module RadiusShorten
open scoped Classical
noncomputable section

variable {ι F : Type} [Fintype ι] [Field F] [Fintype F] {t : ℕ}
    (v : ℕ → Terms) (pat : ι → FirstPair t)

theorem before (n : ℕ) (rest : List (Step ι)) (tail : ready (exposed pat n) rest) :
    ready ∅ (plan v pat n ++ rest) := by
  induction n generalizing rest with
  | zero => simpa [plan,exposed_zero] using tail
  | succ n ih =>
    rw [plan,List.append_assoc]
    apply ih
    split
    · subst n
      simpa [exposed_zero,exposed_one] using tail
    · rw [List.singleton_append,ready,exposed_step]
      exact ⟨(issue_clean v pat n).1,(issue_clean v pat n).2,tail⟩

theorem length (n : ℕ) : (plan v pat n).length = n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [plan,List.length_append,ih]
    split <;> simp <;> omega

theorem test (R : Rates) (field : Fintype.card F = 2^64) {q : Fin t → ℝ}
    (he : 0 ≤ emptyMass q) (hq : ∀ i, 0 ≤ q i) (bad : Finset (ι → F))
    (large : ∀ x ∈ bad, ∃ pat, (2:ℝ)^280 ≤ patternWeight q pat * start R (plan v pat t) x) :
    (bad.card : ℝ) * 2^280 ≤ Fintype.card (ι → F) := by
  apply trial_exception he hq 0 (fun pat => start R (plan v pat t))
    (fun _ _ => play_pos _ _ _ _ _) _ bad large
  intro z
  have ok : ready ∅ (plan v z t) := by simpa using before v z t [] (by simp [ready])
  have h := play_under R (plan v z t) (A := Fin 0 → F) (fun _ => 0) ∅ ok field 0
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin,pow_zero] at h
  exact h

end
end RadiusL2.Plain

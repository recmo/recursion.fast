import RadiusGroupPlain

namespace RadiusCollect
open RadiusCover

def Remaining (Q : ℕ → ℕ → ℕ → Prop) (a : Tree) (ids : List ℕ) :=
  localProofs (fun l h j => j ∉ ids → Q l h j) a 0 (10^10)

theorem restore (Q : ℕ → ℕ → ℕ → Prop) (a : Tree) (ids : List ℕ) (i : ℕ)
    (P : ℕ → ℕ → Bool) (test : Plain.inspect P i a 0 (10^10) = true)
    (sound : ∀ l h, P l h = true → Q l h i)
    (other : Remaining Q a (i::ids)) : Remaining Q a ids := by
  have ok := Plain.inspect_sound P i a 0 (10^10) test
  unfold Remaining at *
  clear test
  generalize 0 = l, 10^10 = h at *
  have step (l h m : ℕ)
      (x : obligations (fun l h j => i = j → P l h = true) l h m)
      (y : obligations (fun l h j => j ∉ i::ids → Q l h j) l h m) :
      obligations (fun l h j => j ∉ ids → Q l h j) l h m := by
    intro j bit hj
    by_cases e : i = j
    · subst j
      exact sound _ _ (x i bit rfl)
    · exact y j bit (by simp [Ne.symm e,hj])
  induction a generalizing l h with
  | stop m => exact step l h m ok other
  | fork m a b ia ib =>
    rw [localProofs] at ok other ⊢
    exact ⟨step _ _ _ ok.1 other.1,ia _ _ other.2.1 ok.2.1,ib _ _ other.2.2 ok.2.2⟩

theorem finish_remaining (Q : ℕ → ℕ → ℕ → Prop) (a : Tree) (ok : Remaining Q a []) :
    localProofs Q a 0 (10^10) :=
  strengthen _ _ (fun _ _ _ h => h (by simp)) a _ _ ok

end RadiusCollect
#print axioms RadiusCollect.restore

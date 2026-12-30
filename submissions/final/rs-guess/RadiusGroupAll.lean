import RadiusGroupSkip

namespace RadiusCollect
open RadiusCover

def CheckedAt (Q : ℕ → ℕ → ℕ → Prop) (i : ℕ) (t : Tree) (a b : ℕ) :=
  localProofs (fun l h j => i = j → Q l h i) t a b

theorem checked_at (Q : ℕ → ℕ → ℕ → Prop) (i : ℕ) (t : Tree)
    (test : ℕ → ℕ → Bool) (passed : Plain.inspect test i t 0 (10^10) = true)
    (sound : ∀ l h, test l h = true → Q l h i) :
    CheckedAt Q i t 0 (10^10) :=
  strengthen (fun l h j => i = j → test l h = true) _
    (fun l h _ ok e => sound l h (ok e)) _ _ _ (Plain.inspect_sound _ _ _ _ _ passed)

def maskBound (n : ℕ) : Tree → Bool
  | .stop m => decide (m < 2^n)
  | .fork m a b => decide (m < 2^n) && maskBound n a && maskBound n b

theorem combine_checked (Q : ℕ → ℕ → ℕ → Prop) (n : ℕ) (t : Tree) (l h : ℕ)
    (small : maskBound n t = true)
    (tests : ∀ i ∈ List.range n, CheckedAt Q i t l h) : localProofs Q t l h := by
  have here (m l h : ℕ) (le : m < 2^n)
      (test : ∀ i ∈ List.range n, obligations (fun l h j => i = j → Q l h i) l h m) :
      obligations Q l h m := by
    intro i bit
    have mem : i < n := by
      by_contra! e
      have mlt := le.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) e)
      exact Bool.false_ne_true ((Nat.testBit_lt_two_pow mlt).symm.trans bit)
    exact test i (List.mem_range.mpr mem) i bit rfl
  induction t generalizing l h with
  | stop m => exact here m l h (of_decide_eq_true small) tests
  | fork m a b left right =>
    simp only [maskBound,Bool.and_eq_true,decide_eq_true_eq] at small
    simp only [CheckedAt,localProofs] at tests
    rw [localProofs]
    exact ⟨here _ _ _ small.1.1 (fun i hi => (tests i hi).1),
      left _ _ small.1.2 (fun i hi => (tests i hi).2.1),
      right _ _ small.2 (fun i hi => (tests i hi).2.2)⟩

end RadiusCollect
#print axioms RadiusCollect.combine_checked

/- A common tree checks the interval cover of every leaf at once. -/
namespace RadiusCover

inductive Tree where
  | stop (mask : Nat)
  | fork (mask : Nat) (left right : Tree)

/-- The bits that cover the entire interval at a node. -/
def covered : Tree → Nat
  | .stop mask => mask
  | .fork mask a b => mask ||| (covered a &&& covered b)

/-- A set bit requires a local proof for this leaf on this interval. -/
def obligations (P : Nat → Nat → Nat → Prop) (l h mask : Nat) : Prop :=
  ∀ i, mask.testBit i = true → P l h i

def localProofs (P : Nat → Nat → Nat → Prop) : Tree → Nat → Nat → Prop
  | .stop mask, l, h => obligations P l h mask
  | .fork mask a b, l, h =>
    obligations P l h mask ∧ localProofs P a l ((l+h)/2) ∧ localProofs P b ((l+h)/2) h

theorem sound (P : Nat → Nat → Nat → Prop)
    (join : ∀ l m h i, l ≤ m → m ≤ h → P l m i → P m h i → P l h i)
    (t : Tree) (l h : Nat) (lh : l ≤ h) (localOk : localProofs P t l h) :
    obligations P l h (covered t) := by
  induction t generalizing l h with
  | stop mask => exact localOk
  | fork mask a b left right =>
    rw [localProofs] at localOk
    obtain ⟨here,ha,hb⟩ := localOk
    intro i hi
    simp only [covered, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
      Bool.and_eq_true] at hi
    rcases hi with own | ⟨ia,ib⟩
    · exact here i own
    · exact join l ((l+h)/2) h i (by omega) (by omega)
        (left _ _ (by omega) ha i ia) (right _ _ (by omega) hb i ib)

theorem all_leaves (P : Nat → Nat → Nat → Prop)
    (join : ∀ l m h i, l ≤ m → m ≤ h → P l m i → P m h i → P l h i)
    (t : Tree) (h n : Nat) (cover : covered t = 2^n-1)
    (localOk : localProofs P t 0 h) (i : Nat) (hi : i < n) : P 0 h i := by
  apply sound P join t 0 h (Nat.zero_le h) localOk i
  simp [cover,Nat.testBit_two_pow_sub_one,hi]

end RadiusCover

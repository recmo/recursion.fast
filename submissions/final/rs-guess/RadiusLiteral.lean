import RadiusFastSign

namespace RadiusCollect.Literal
open RadiusHistory RadiusHistory.Band Scalar Scalar.FastTable
noncomputable section

/-- Inputs shared by every frequency interval on one leaf. -/
structure Term where
  spread : ℕ
  square : ℕ
  center : ℕ
  plus : List RadiusSlotWord.Correction
  minus : List RadiusSlotWord.Correction

structure Side where
  bot : ℕ
  tip : ℕ
  squares : List Term

structure Row where
  key : Range
  idxP : ℕ
  idxN : ℕ
  one : Side
  two : Side

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul

def residual (a : Price) (v : ℕ → ℤ) (r : ℕ) (s : Term) :=
  let z := 10000000 *ₙ s.center
  let u := 1000000 *ₙ FastTable.ceil a.tip r +ₙ Fast.dotN v Fast.neg s.plus -ₙ
    (z +ₙ Fast.dotN v Int.toNat s.plus)
  let d := z +ₙ 1000000 *ₙ FastTable.ceil a.botN r +ₙ Fast.dotN v Fast.neg s.minus -ₙ
    (10000000000000 +ₙ Fast.dotN v Int.toNat s.minus)
  u +ₙ (d -ₙ u)

def charge (a : Price) (v : ℕ → ℤ) (r e : ℕ) (x : Term) :=
  x.spread *ₙ 1000000000000 *ₙ (a.scatter +ₙ (e *ₙ 10000) *ₙ a.history) +ₙ
  x.square *ₙ Nat.pow (residual a v r x) 2

def debit (a : Price) (v : ℕ → ℤ) (r e : ℕ) (s : Side) :=
  (s.bot *ₙ a.botN +ₙ s.tip *ₙ a.tip) *ₙ 10000000000000000000 +ₙ
    s.squares.foldr (fun x z => charge a v r e x +ₙ z) 0

def loss (a : FastTable.Pair) (v : ℕ → ℤ) (e : ℕ) (x : Row) :=
  (x.idxN *ₙ a.idxP +ₙ x.idxP *ₙ a.idxN) *ₙ 10000000000000000000 +ₙ
  debit a.one v x.key.count e x.one +ₙ
  debit a.two v x.key.count e x.two

def gain (a : FastTable.Pair) (x : Row) :=
  (x.idxP *ₙ a.idxP +ₙ x.idxN *ₙ a.idxN) *ₙ 10000000000000000000

def positive (base : ℤ) (xs : List Row) (e : ℕ) (dual : List ℕ)
    (v : ℕ → ℤ) (a : Range → FastTable.Pair) :=
  let b := base + 100*dualInt dual v*10^19
  Nat.ble (Nat.succ (Fast.neg b +ₙ xs.foldr (fun x z => loss (a x.key) v e x +ₙ z) 0))
    (b.toNat +ₙ xs.foldr (fun x z => gain (a x.key) x +ₙ z) 0)

def passed (base : ℤ) (xs : List Row) (dual : List ℕ) (e : ℕ) (cs : List Cut)
    (k m n l h c step lo hi : ℕ) :=
  let vs := vector k m n l h c step lo hi cs (Scalar.cuts l h l) (Scalar.cuts l h h)
  decide (l < h) && decide (h ≤ TiltFloor.Y) &&
    xs.all (fun x => validRange x.key) &&
    positive base xs e dual (leftInt vs) (Scalar.fastPair l h l) &&
    positive base xs e dual (rightInt vs) (Scalar.fastPair l h h)

end
end RadiusCollect.Literal

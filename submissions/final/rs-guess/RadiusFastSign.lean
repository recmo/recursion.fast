import RadiusFastTable

namespace RadiusCollect.Fast
open RadiusHistory RadiusHistory.Band RangeData Scalar Scalar.FastTable
noncomputable section

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul

def neg (x : ℤ) := (-x).toNat

def dotN (v : ℕ → ℤ) (f : ℤ → ℕ) (cs : List RadiusSlotWord.Correction) :=
  cs.foldr (fun c z => c.coefficient *ₙ f (v c.input) +ₙ z) 0

def residual (a : Price) (v : ℕ → ℤ) (r word : ℕ) :=
  let s := RadiusSlotWord.unpackSlot word
  let z := 10000000 *ₙ s.center
  let u := 1000000 *ₙ FastTable.ceil a.tip r +ₙ dotN v neg s.plus -ₙ
    (z +ₙ dotN v Int.toNat s.plus)
  let d := z +ₙ 1000000 *ₙ FastTable.ceil a.botN r +ₙ dotN v neg s.minus -ₙ
    (10000000000000 +ₙ dotN v Int.toNat s.minus)
  u +ₙ (d -ₙ u)

def charge (a : Price) (v : ℕ → ℤ) (r e : ℕ) (x : ℕ × Terms) :=
  neg x.2.spread *ₙ 1000000000000 *ₙ (a.scatter +ₙ (e *ₙ 10000) *ₙ a.history) +ₙ
  neg x.2.square *ₙ Nat.pow (residual a v r x.1) 2

def offset (r : ℕ) (xs : Bucket) : ℤ :=
  (xs.map (fun x => x.2.fixed)).sum + (slope xs).toNat * (r:ℤ)

def debit (a : Price) (v : ℕ → ℤ) (r e : ℕ) (xs : Bucket) :=
  ((slope xs).toNat *ₙ a.botN +ₙ neg (slope xs) *ₙ a.tip) *ₙ 10000000000000000000 +ₙ
    xs.foldr (fun x z => charge a v r e x +ₙ z) 0

def loss (a : FastTable.Pair) (v : ℕ → ℤ) (e : ℕ) (x : Entry) :=
  (neg x.diff *ₙ a.idxP +ₙ x.diff.toNat *ₙ a.idxN) *ₙ 10000000000000000000 +ₙ
  debit a.one v x.key.count e x.one +ₙ
  debit a.two v x.key.count e x.two

def gain (a : FastTable.Pair) (x : Entry) :=
  (x.diff.toNat *ₙ a.idxP +ₙ neg x.diff *ₙ a.idxN) *ₙ 10000000000000000000

def base (p : Plan) : ℤ :=
  (p.fixed + ((merge p.rows).map fun x =>
    offset x.key.count x.one + offset x.key.count x.two).sum)*10^26

def positive (p : Plan) (e : ℕ) (dual : List ℕ) (v : ℕ → ℤ) (a : Range → FastTable.Pair) :=
  let b := base p + 100*dualInt dual v*10^19
  let xs := merge p.rows
  Nat.ble (Nat.succ (neg b +ₙ xs.foldr (fun x z => loss (a x.key) v e x +ₙ z) 0))
    (b.toNat +ₙ xs.foldr (fun x z => gain (a x.key) x +ₙ z) 0)

def passed (p : Plan) (dual : List ℕ) (e : ℕ) (cs : List Cut)
    (k m n l h c step lo hi : ℕ) :=
  let vs := vector k m n l h c step lo hi cs (cuts l h l) (cuts l h h)
  decide (l < h) && decide (h ≤ TiltFloor.Y) &&
    (merge p.rows).all (fun x => validRange x.key) &&
    positive p e dual (leftInt vs) (Scalar.fastPair l h l) &&
    positive p e dual (rightInt vs) (Scalar.fastPair l h h)

end
end RadiusCollect.Fast

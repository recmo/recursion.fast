import RadiusGroupCheck

namespace RadiusCollect.Scalar
open RadiusHistory.TiltFloor RangeData
noncomputable section

/- Compute the same rounded integers as the scalar evaluator. Keep natural
   number operations visible to kernel reduction, delaying signed subtraction
   to the two outputs which can have either sign. -/
namespace FastTable
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixr:80 " ^ₙ " => Nat.pow

def ceil (n d : ℕ) := (n +ₙ d -ₙ 1) /ₙ d
def upper (l a : ℕ) := ceil ((Y -ₙ l) ^ₙ a *ₙ decimalScale) (Y ^ₙ a)

def fmin (x y : ℕ) := x -ₙ (x -ₙ y)

def data (l h : ℕ) (k : Range) : RangeData :=
  let j := k.start -ₙ 1
  let b := j +ₙ k.count
  let w := (h -ₙ l) ^ₙ 2
  let g := ceil (w *ₙ b *ₙ (b -ₙ 1)) 8000000000
  let cap := ceil (w *ₙ decimalScale) (4 *ₙ l ^ₙ 2)
  let e := ceil (g *ₙ upper l (k.start -ₙ 2)) decimalScale
  let v := g *ₙ upper l (k.start -ₙ 3)
  let two := cond (Nat.beq l 0) e (fmin e cap)
  let three := fmin (cond (Nat.beq l 0) g (fmin g cap))
    (ceil (v *ₙ (b -ₙ 2) *ₙ h) 3000000000000000000000)
  let p := upper l (j -ₙ 1) *ₙ h
  ⟨j,k.count,g,two,three,ceil two 10000,ceil (3 *ₙ three) 10000,
   ceil (upper l j *ₙ h) Y,
   cond (Nat.ble b 1) 0 (ceil (p *ₙ (Y +ₙ ((j -ₙ 1) +ₙ 1) *ₙ h)) (Y ^ₙ 2))⟩

def miss (x i : ℕ) := (Y -ₙ x) ^ₙ i *ₙ (Y -ₙ x)
def mass (x i : ℕ) := (Y -ₙ x) ^ₙ i *ₙ (Y +ₙ i *ₙ x)

-- Expand the signed expressions before truncating to avoid losing a cancellation.
def sum (x a r : ℕ) (two : Bool) :=
  let b := a +ₙ r
  let u := miss x a *ₙ Y ^ₙ r
  cond two (u +ₙ mass x a *ₙ Y ^ₙ r -ₙ (miss x b +ₙ mass x b))
    (u -ₙ miss x b)

def column (x a r : ℕ) (two : Bool) : Fields :=
  let b := a +ₙ r
  let endpoint := cond two (mass x) (miss x)
  let n := cond (Nat.beq x 0) r (sum x a r two)
  let d := cond (Nat.beq x 0) 1 (x *ₙ Y ^ₙ b)
  let m := n *ₙ decimalScale
  ⟨m /ₙ d,ceil m d,ceil (endpoint a *ₙ decimalScale) (Y ^ₙ (a +ₙ 1)),
   endpoint (b -ₙ 1) *ₙ decimalScale /ₙ Y ^ₙ ((b -ₙ 1) +ₙ 1)⟩

def weight (x a r : ℕ) :=
  let b := a +ₙ r
  let u := Y *ₙ (miss x a *ₙ Y ^ₙ r) +ₙ (Y -ₙ x) *ₙ mass x a *ₙ Y ^ₙ r
  let v := Y *ₙ miss x b +ₙ (Y +ₙ (r -ₙ 1) *ₙ x) *ₙ mass x b
  (u -ₙ v) *ₙ decimalScale /ₙ (x *ₙ x *ₙ Y ^ₙ b)

-- Both differences can be negative, so include the product of their negative parts.
def prod (a b c d : ℕ) := (a -ₙ b) *ₙ (c -ₙ d) +ₙ (b -ₙ a) *ₙ (d -ₙ c)

-- The lower price and index each represent a signed difference of two naturals.
structure Price where
  botP : ℕ
  botN : ℕ
  tip : ℕ
  scatter : ℕ
  history : ℕ

def Price.toTicks (p : Price) : Ticks :=
  ⟨(p.botP:ℤ)-p.botN,p.tip,p.scatter,p.history⟩

structure Pair where
  one : Price
  two : Price
  idxP : ℕ
  idxN : ℕ

def Pair.toEndTicks (p : Pair) : EndTicks :=
  ⟨p.one.toTicks,p.two.toTicks,(p.idxP:ℤ)-p.idxN⟩

def ticks (s : Fields) (r dl dh rate : ℕ) : Price :=
  let u := r *ₙ 10000000
  let v := ceil s.high 10000 +ₙ r *ₙ dl
  let t := u +ₙ r *ₙ dh -ₙ s.low /ₙ 10000
  let p := prod (r *ₙ dh *ₙ 10000 +ₙ v *ₙ 10000) (r *ₙ s.last)
    (t *ₙ 10000 +ₙ r *ₙ (s.first +ₙ dl *ₙ 10000)) (r *ₙ decimalScale)
  ⟨u,v,t,ceil p (r *ₙ 100000000),ceil (rate *ₙ t) decimalScale⟩

-- Keep the key independent of the cell so adjacent endpoints share columns.
def ends (x : ℕ) (k : Range) (s : RangeData) : Pair :=
  let a := k.start -ₙ 1
  let r := k.count
  let z := weight x a r
  let d := 3 *ₙ s.gap3 *ₙ r *ₙ (r -ₙ 1)
  ⟨ticks (column x a r false) r 0 s.e s.one,
   ticks (column x a r true) r s.e s.g s.two,
   (2 *ₙ z -ₙ d) /ₙ 20000,ceil (d -ₙ 2 *ₙ z) 20000⟩

theorem fmin_eq (x y : ℕ) : fmin x y = min x y := by
  change x-(x-y) = min x y
  omega

theorem at_zero (x a b : ℕ) : cond (Nat.beq x 0) a b = if x = 0 then a else b := by
  cases x <;> rfl

theorem at_one (x a b : ℕ) : cond (Nat.ble x 1) a b = if x < 2 then a else b := by
  match x with
  | 0 | 1 | _+2 => rfl

theorem upper_eq (l a : ℕ) : upper l a = upperMiss l a := by
  cases a with
  | zero => rfl
  | succ a =>
    change ceil ((Y-l)^(a+1)*decimalScale) (Y^(a+1)) =
      ceil ((Y-l)^a*(Y-l)*decimalScale) (Y^(a+1))
    rw [pow_succ (Y-l)]

theorem data_eq (l h : ℕ) (k : Range) : data l h k = row l h k := by
  unfold data
  simp only [upper_eq,fmin_eq,at_zero,at_one]
  rfl

theorem sum_eq (x a r : ℕ) (two : Bool) :
    sum x a r two = (if two then Telescope.B x a r else Telescope.A x a r).toNat := by
  cases two
  · change Telescope.miss x a * Y^r - Telescope.miss x (a+r) = (Telescope.A x a r).toNat
    rw [← Int.toNat_sub]; push_cast; rfl
  · change Telescope.miss x a * Y^r + Telescope.mass x a * Y^r -
      (Telescope.miss x (a+r) + Telescope.mass x (a+r)) = (Telescope.B x a r).toNat
    rw [← Int.toNat_sub]; unfold Telescope.B Telescope.A; push_cast
    congr 1; ring

theorem column_eq (x a r : ℕ) (two : Bool) :
    column x a r two = Telescope.columns two x a r := by
  unfold column
  simp only [at_zero,sum_eq]
  by_cases hz : x = 0
  · cases two <;> simp only [Telescope.columns,Telescope.sums,ite_eq_left hz] <;> rfl
  · cases two <;> simp only [Telescope.columns,Telescope.sums,ite_eq_right hz] <;> rfl

theorem weight_eq (x a r : ℕ) (hx : x ≤ Y) (hr : 0 < r) :
    weight x a r = (Telescope.wt x a r).down := by
  by_cases hz : x = 0
  · subst x
    unfold weight
    simp [Telescope.wt,Telescope.Ratio.down]
    exact Nat.div_zero _
  simp only [Telescope.wt,hz,↓reduceIte,Telescope.Ratio.down]
  suffices (Telescope.C x a r).toNat =
      Y * (Telescope.miss x a * Y^r) + (Y-x) * Telescope.mass x a * Y^r -
      (Y * Telescope.miss x (a+r) + (Y+(r-1)*x)*Telescope.mass x (a+r)) by rw [this]; rfl
  rw [← Int.toNat_sub]
  unfold Telescope.C Telescope.A
  push_cast [Nat.cast_sub hx,Nat.cast_sub hr]
  congr 1; ring

theorem prod_eq (a b c d : ℕ) :
    prod a b c d = (((a:ℤ)-b)*(c-d:ℤ)).toNat := by
  change (a-b)*(c-d)+(b-a)*(d-c) = _
  rcases le_total a b with h|h <;> rcases le_total c d with k|k
  · rw [Nat.sub_eq_zero_of_le h,zero_mul,zero_add,← Int.toNat_sub b a,
      ← Int.toNat_sub d c,← Int.toNat_mul (by omega) (by omega)]
    congr 1; ring
  · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)),
      Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le k,zero_mul,mul_zero,zero_add]
  · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)),
      Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le k,zero_mul,mul_zero,zero_add]
  · rw [Nat.sub_eq_zero_of_le h,zero_mul,add_zero,← Int.toNat_sub a b,
      ← Int.toNat_sub c d,← Int.toNat_mul (by omega) (by omega)]

theorem ticks_eq (s : Fields) (r dl dh rate : ℕ) :
    (ticks s r dl dh rate).toTicks = price s r dl dh rate := by
  let v := divideUp s.high 10000 + r*dl
  let t := r*10^7+r*dh-s.low/10000
  have bot : ((r*10000000:ℕ):ℤ)-v = r*(10^7:ℤ)-divideUp s.high 10000-r*(dl:ℤ) := by
    unfold v; push_cast; ring
  have mm : prod (r * dh * 10000 + v * 10000) (r*s.last)
      (t * 10000 + r * (s.first + dl * 10000)) (r * decimalScale) =
      ((r*(10^11 + (dh:ℤ)*10000 - s.last) - (r*(10^7:ℤ)-divideUp s.high 10000-r*(dl:ℤ))*10000) *
       ((t:ℤ)*10000-r*(10^11-(s.first:ℤ)-dl*10000))).toNat := by
    rw [prod_eq]; unfold v decimalScale; push_cast
    apply congrArg Int.toNat
    ring
  change (⟨((r*10000000:ℕ):ℤ)-v,t,divideUp (prod (r * dh * 10000 + v * 10000) (r*s.last)
      (t * 10000 + r * (s.first + dl * 10000)) (r * decimalScale)) (r*10^8),
      divideUp (rate*t) decimalScale⟩ : Ticks) = _
  rw [mm,bot]
  rfl

theorem idx_eq (z d : ℕ) :
    (((2*z-d)/20000:ℕ):ℤ)-ceil (d-2*z) 20000 = (2*(z:ℤ)-d)/20000 := by
  change (((2*z-d)/20000:ℕ):ℤ)-(((d-2*z+20000-1)/20000:ℕ):ℤ) = _
  omega

theorem ends_eq (l h x : ℕ) (k : Range) (hx : x ≤ Y) (hr : 0 < k.count) :
    (ends x k (data l h k)).toEndTicks = endTicks x (row l h k) := by
  unfold ends Pair.toEndTicks
  dsimp only
  simp only [ticks_eq,column_eq,weight_eq x _ k.count hx hr,data_eq]
  exact congrArg (EndTicks.mk _ _) (idx_eq _ _)

end FastTable

def fastPair (l h x : ℕ) (k : Range) := FastTable.ends x k (FastTable.data l h k)
def fastTable (l h x : ℕ) (k : Range) := (fastPair l h x k).toEndTicks

theorem fastTable_eq (l h x : ℕ) (k : Range) (hx : x ≤ Y) (_hs : 0 < k.start) (hc : 0 < k.count) :
    fastTable l h x k = table l h x k := by
  unfold fastTable fastPair table
  exact FastTable.ends_eq _ _ _ _ hx hc

end
end RadiusCollect.Scalar
#print axioms RadiusCollect.Scalar.fastTable_eq

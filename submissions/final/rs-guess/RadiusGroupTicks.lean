import RadiusGroupOutward

namespace RadiusCollect
noncomputable section

/-- Linear quantities use 10⁷ ticks per unit. The squared spread uses 10¹⁴. -/
structure Ticks where
  bot : ℤ
  tip : ℕ
  scatter : ℕ
  history : ℕ

def ticks (z : ℤ) := (z:ℝ)/10^7

def Ticks.projection (v : Ticks) : Projection :=
  ⟨ticks v.bot,ticks v.tip,v.scatter/10^14,ticks v.history⟩

def Ticks.OK (v : Ticks) (s : Fields) (r dl dh rate : ℕ) :=
  let f : ℤ := r*(10^11 + (dh:ℤ)*10000 - s.last)-v.bot*10000
  let g : ℤ := (v.tip:ℤ)*10000-r*(10^11-(s.first:ℤ)-dl*10000)
  v.bot*10000 ≤ r*(10^11-(dl:ℤ)*10000)-s.high ∧
  r*(10^11+(dh:ℤ)*10000)-s.low ≤ (v.tip:ℤ)*10000 ∧
  f*g ≤ (r:ℤ)*v.scatter*10^8 ∧
  rate*v.tip ≤ v.history*10^11

theorem Ticks.pays (v : Ticks) (s : Fields) (r dl dh rate : ℕ)
    (pos : 0 < r) (ok : v.OK s r dl dh rate) :
    s.Pays v.projection r (ticks dl) (ticks dh) (units rate) := by
  obtain ⟨a,b,c,e⟩ := ok
  have x := Int.cast_le (R:=ℝ) |>.mpr a
  have y := Int.cast_le (R:=ℝ) |>.mpr b
  have z := Int.cast_le (R:=ℝ) |>.mpr c
  have w := Nat.cast_le (α:=ℝ) |>.mpr e
  push_cast at x y z w
  constructor
  · simp only [projection,ticks,units,decimalScale,Int.cast_natCast]
    linarith only [x]
  · simp only [projection,ticks,units,decimalScale,Int.cast_natCast]
    linarith only [y]
  · apply (div_le_iff₀ (show (0:ℝ) < r by positivity)).mpr
    simp only [projection,ticks,units,decimalScale,Int.cast_natCast]
    linarith only [z]
  · simp only [projection,ticks,units,decimalScale,Int.cast_natCast]
    linarith only [w]

end
end RadiusCollect
#print axioms RadiusCollect.Ticks.pays

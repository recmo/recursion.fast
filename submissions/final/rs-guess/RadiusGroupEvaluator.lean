import RadiusGroupInteger

namespace RadiusCollect.Scalar
open RadiusHistory.TiltFloor RadiusBinaryBlocks RangeData
noncomputable section

def divideUp (x d : ℕ) := (x+d-1)/d

structure Gap where
  base : ℕ
  two : ℕ
  three : ℕ

def gap (l h f b : ℕ) : Gap :=
  let w := (h-l)^2
  let g := divideUp (w*b*(b-1)) (8*10^9)
  let cap := divideUp (w*decimalScale) (4*l^2)
  let e := divideUp (g*upperMiss l (f-2)) decimalScale
  let v := g*upperMiss l (f-3)
  ⟨g,(if l = 0 then e else min e cap),min (if l = 0 then g else min g cap) (divideUp (v*(b-2)*h) (3*decimalScale*Y))⟩

def row (l h : ℕ) (k : Range) : RangeData :=
  let j := k.start-1
  let b := j+k.count
  let g := gap l h k.start b
  let one := divideUp (upperMiss l j*h) Y
  let r := upperMiss l (j-1)*h
  let two := if b < 2 then 0 else divideUp (r*(Y+((j-1)+1)*h)) (Y^2)
  ⟨j,k.count,g.base,g.two,g.three,
    divideUp g.two 10000,divideUp (3*g.three) 10000,one,two⟩

def price (s : Fields) (r dl dh rate : ℕ) : Ticks :=
  let bot : ℤ := r*(10^7:ℤ)-divideUp s.high 10000-r*(dl:ℤ)
  let tip : ℕ := r*10^7+r*dh-s.low/10000
  let f : ℤ := r*(10^11 + (dh:ℤ)*10000 - s.last)-bot*10000
  let g : ℤ := (tip:ℤ)*10000-r*(10^11-(s.first:ℤ)-dl*10000)
  ⟨bot,tip,divideUp (f*g).toNat (r*10^8),divideUp (rate*tip) decimalScale⟩

def endTicks (x : ℕ) (s : RangeData) : EndTicks :=
  let z := (Telescope.wt x s.j s.r).down
  let d := 3*s.gap3*s.r*(s.r-1)
  let f (two : Bool) := Telescope.columns two x s.j s.r
  ⟨price (f false) s.r 0 s.e s.one,price (f true) s.r s.e s.g s.two,(2*(z:ℤ)-d)/20000⟩

def cut (x i : ℕ) (g : Gap) : CutTicks :=
  let m := probability x true i
  ⟨(10^7:ℤ)-divideUp (m.up+g.two) 10000,
    (divideUp (2*decimalScale+3*g.three-m.down) 10000:ℤ)-10^7⟩

end
end RadiusCollect.Scalar

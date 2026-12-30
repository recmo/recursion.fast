import RadiusGroupRates

namespace RadiusCollect
open RadiusHistory.TiltFloor RadiusBinaryBlocks
noncomputable section

structure RangeData where
  j : ℕ
  r : ℕ
  base : ℕ
  gap2 : ℕ
  gap3 : ℕ
  e : ℕ
  g : ℕ
  one : ℕ
  two : ℕ

namespace RangeData
variable (s : RangeData)

def Good (l h : ℕ) :=
  0 < s.r ∧
  gapOK l h (s.j+s.r) s.base (upperMiss l (s.j-1)) (upperMiss l (s.j-2)) s.gap2 s.gap3 ∧
  s.gap2 ≤ s.e*10000 ∧ 3*s.gap3 ≤ s.g*10000 ∧
  upperMiss l s.j*h ≤ s.one*Y ∧
  (s.j+s.r < 2 ∨ upperMiss l (s.j-1)*h*(Y+((s.j-1)+1)*h) ≤ s.two*Y^2)

def idxOK (x : ℕ) (z : ℤ) :=
  20000*z+3*s.gap3*(s.r:ℤ)*(s.r-1:ℕ) ≤ 2*((Telescope.wt x s.j s.r).down:ℤ)

theorem index_test {x : ℕ} (fit : x ≤ Y) (z : ℤ) (test : s.idxOK x z)
    (pos : 0 < s.r) {g : ℝ} (e : g ≤ units s.gap3) :
    ticks z ≤ index (s.j+1) s.r (coord x) - 3*g*(s.r*((s.r:ℝ)-1)/2) := by
  have t := Int.cast_le (R:=ℝ) |>.mpr test
  push_cast [Nat.cast_sub pos] at t
  have p : 0 ≤ (s.r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast pos)
  have r := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ s.r*((s.r:ℝ)-1))
  have raw : units ((Telescope.wt x s.j s.r).down) ≤ index (s.j+1) s.r (coord x) :=
    Telescope.index_valid fit _ _
  unfold ticks
  unfold units decimalScale at raw r
  push_cast at raw r
  linarith only [t,r,raw]

structure EndTicks where
  one : Ticks
  two : Ticks
  idx : ℤ

def EndTicks.column (a : EndTicks) : Column :=
  ⟨a.one.projection,a.two.projection,ticks a.idx⟩

def Check (x : ℕ) (v : EndTicks) :=
  v.one.OK (Telescope.columns false x s.j s.r) s.r 0 s.e s.one ∧
  v.two.OK (Telescope.columns true x s.j s.r) s.r s.e s.g s.two ∧
  s.idxOK x v.idx

theorem correct {l h x : ℕ} (lh : l ≤ h) (fit : h ≤ Y) (hx : x ≤ Y)
    (good : s.Good l h) (v : EndTicks) (check : s.Check x v) :
    RowOK (coord l) (coord h) (coord x) s.j s.r v.column := by
  obtain ⟨pos,cap,e,g,one,two⟩ := good
  have fl := lh.trans fit
  have p := miss_ok fl (s.j-1)
  have q := miss_ok fl (s.j-2)
  rw [show s.j-1 = s.j+1-2 by omega] at p
  rw [show s.j-2 = s.j+1-3 by omega] at q
  obtain ⟨a,c⟩ := gaps lh fit (s.j+1) p q cap
  have c' : 3*err3 (coord l) (coord h) (s.j+1) (s.j+s.r) ≤ units (3*s.gap3) := by
    unfold units at c ⊢
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left c (by norm_num)
  have low : 0 ≤ coord x := by unfold coord RadiusHistory.TiltFloor.coord Y; positivity
  have high : coord x ≤ 1 := (RadiusHistory.Band.coord_mono hx).trans
    (by norm_num [RadiusHistory.TiltFloor.coord,Y])
  obtain ⟨m,n⟩ := tail_mono low high
  obtain ⟨u,w⟩ := error_pos lh fit (s.j+1) (s.j+s.r)
  dsimp only [RowOK,EndTicks.column]
  rw [show s.j+1+s.r-1 = s.j+s.r by omega]
  refine ⟨?_,?_,s.index_test hx _ check.2.2 pos c⟩
  · exact outward pos (Telescope.fields_valid false hx _ _ pos) (Ticks.pays _ _ _ _ _ _ pos check.1)
      (by simp [ticks]) (round_ticks a e) (one_rate fl s.j one)
      (by simp only [Ticks.projection,ticks,Int.cast_natCast]; positivity) (by positivity) m
  · exact outward pos (Telescope.fields_valid true hx _ _ pos) (Ticks.pays _ _ _ _ _ _ pos check.2.1)
      (round_ticks a e) (round_ticks c' g) (two_rate fl (s.j-1) rfl two)
      (by simp only [Ticks.projection,ticks,Int.cast_natCast]; positivity) (by positivity) n

end RangeData
end
end RadiusCollect
#print axioms RadiusCollect.RangeData.correct

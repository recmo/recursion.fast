import RadiusGroupConstruct

namespace RadiusCollect.Scalar
open RadiusHistory.TiltFloor RangeData
noncomputable section

theorem price_ok (s : Fields) (r dl dh rate : ℕ) (pos : 0 < r) :
    (price s r dl dh rate).OK s r dl dh rate := by
  let bot : ℤ := r*(10^7:ℤ)-divideUp s.high 10000-r*(dl:ℤ)
  let tip : ℕ := r*10^7+r*dh-s.low/10000
  let f : ℤ := r*(10^11 + (dh:ℤ)*10000 - s.last)-bot*10000
  let g : ℤ := (tip:ℤ)*10000-r*(10^11-(s.first:ℤ)-dl*10000)
  refine ⟨?_,?_,?_,?_⟩
  · have a := Int.ofNat_le.mpr (ceil_le s.high (show 0 < 10000 by decide))
    change bot*10000 ≤ _
    unfold bot
    push_cast at a
    linarith only [a]
  · have a : r*10^7+r*dh ≤ tip+s.low/10000 := by unfold tip; omega
    have b := Nat.div_mul_le_self s.low 10000
    have t := Int.ofNat_le.mpr a
    have u := Int.ofNat_le.mpr b
    change _ ≤ (tip:ℤ)*10000
    push_cast at t u
    linarith only [t,u]
  · have a := Int.ofNat_le.mpr (ceil_le (f*g).toNat (show 0 < r*10^8 by positivity))
    rw [Int.natCast_mul,Int.natCast_mul,mul_right_comm] at a
    exact (Int.self_le_toNat _).trans a
  · exact (ceil_le _ (show 0 < decimalScale by decide)).trans_eq (Nat.mul_comm ..)

theorem end_ok (x : ℕ) (s : RangeData) (pos : 0 < s.r) : s.Check x (endTicks x s) := by
  refine ⟨price_ok _ _ _ _ _ pos,price_ok _ _ _ _ _ pos,?_⟩
  let d := 3*s.gap3*s.r*(s.r-1)
  let z := (Telescope.wt x s.j s.r).down
  have a := Int.ediv_mul_le (2*(z:ℤ)-d) (show (20000:ℤ) ≠ 0 by decide)
  change 20000*((2*(z:ℤ)-d)/20000) + _ ≤ 2*(z:ℤ)
  norm_num [d] at a ⊢
  linarith only [a]

theorem cut_ok (x i : ℕ) (g : Gap) : (cut x i g).OK x g.two g.three i := by
  let m := probability x true i
  have a := ceil_le (m.up+g.two) (show 0 < 10000 by decide)
  have b := ceil_le (2*decimalScale+3*g.three-m.down) (show 0 < 10000 by decide)
  dsimp only [cut,CutTicks.OK,m] at *
  unfold decimalScale at *
  omega

end
end RadiusCollect.Scalar
#print axioms RadiusCollect.Scalar.end_ok

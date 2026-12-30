import RadiusGroupRange

namespace RadiusCollect
open RadiusHistory.TiltFloor RadiusBinaryBlocks
noncomputable section

structure CutTicks where
  low : ℤ
  high : ℤ

def CutTicks.OK (a : CutTicks) (x e g : ℕ) (t : ℕ) :=
  let m := probability x true t
  10000*a.low + m.up + e ≤ 10^11 ∧
  10^11 + 3*(g:ℤ) ≤ 10000*a.high + m.down

theorem CutTicks.sound (a : CutTicks) {x e g : ℕ} (fit : x ≤ Y) (t : ℕ)
    (test : a.OK x e g t) {E G : ℝ} (he : E ≤ units e) (hg : G ≤ units g) :
    ticks a.low ≤ nextHit t (coord x) - E ∧
    nextHit t (coord x) + 3*G ≤ ticks a.high := by
  obtain ⟨le,ge⟩ := test
  have p := Int.cast_le (R:=ℝ) |>.mpr le
  have q := Int.cast_le (R:=ℝ) |>.mpr ge
  obtain ⟨v,u⟩ := Telescope.Ratio.enclose (probability_ok fit true t)
  change units _ ≤ (term (coord x) t).mass at v
  change (term (coord x) t).mass ≤ units _ at u
  have eq : nextHit t (coord x) = 1-(term (coord x) t).mass := by
    simp [nextHit,firstHit,Pair.mass,term,sub_add_eq_sub_sub]
  rw [eq]
  simp only [units,decimalScale,ticks] at u v he hg ⊢
  push_cast at p q u v he hg
  constructor <;> linarith only [u,v,p,q,he,hg]

def cutBracket (a b : CutTicks) : Bracket :=
  ⟨⟨ticks a.low,ticks b.low⟩,⟨ticks a.high,ticks b.high⟩⟩

theorem cut_ticks {l h e g base : ℕ} (lh : l ≤ h) (fit : h ≤ Y)
    (t : ℕ) (a b : CutTicks)
    (test : gapOK l h t base (upperMiss l (t-2)) (upperMiss l (t-3)) e g)
    (left : a.OK l e g t) (right : b.OK h e g t) :
    Outward (cutBracket a b) (tailBracket t (coord l) (coord h)) := by
  have fl := lh.trans fit
  have u := miss_ok fl (t-2)
  have v := miss_ok fl (t-3)
  obtain ⟨p,q⟩ := gaps lh fit t u v test
  have x := a.sound fl t left p q
  have y := b.sound fit t right p q
  exact ⟨x.1,y.1,x.2,y.2⟩

end
end RadiusCollect
#print axioms RadiusCollect.cut_ticks

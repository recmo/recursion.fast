import RadiusGroupVector

namespace RadiusCollect
open RadiusHistory RadiusHistory.Band RadiusBinaryBlocks RangeData
noncomputable section

def CutOK (l h i : ℕ) (u v : CutTicks) :=
  ∃ base e g : ℕ,
    gapOK l h i base (upperMiss l (i-2)) (upperMiss l (i-3)) e g ∧
    u.OK l e g i ∧ v.OK h e g i

def RangeOK (l h : ℕ) (k : Range) (a b : EndTicks) :=
  ∃ s : RangeData, k = ⟨s.j+1,s.r⟩ ∧ s.Good l h ∧ s.Check l a ∧ s.Check h b

theorem RangeOK.ends {l h : ℕ} (lh : l ≤ h) (fit : h ≤ TiltFloor.Y)
    {k : Range} {a b : EndTicks} (test : RangeOK l h k a b) :
    EndsOK a.column b.column (coord l) (coord h) k := by
  obtain ⟨s,rfl,good,left,right⟩ := test
  exact ⟨Nat.succ_pos _,good.1,s.correct lh fit (lh.trans fit) good _ left,
    s.correct lh fit fit good _ right⟩

theorem CutOK.cut {l h i : ℕ} (lh : l ≤ h) (fit : h ≤ TiltFloor.Y)
    {u v : CutTicks} (test : CutOK l h i u v) :
    Outward (cutBracket u v) (tailBracket i (coord l) (coord h)) := by
  obtain ⟨base,e,g,ok,left,right⟩ := test
  exact cut_ticks lh fit i u v ok left right

structure IntegerProof (p : Plan) (dual : List ℕ) (e : ℕ) (cs : List Cut)
    (l h : ℕ) (u v : ℕ → CutTicks) (xs : Vec) (a b : Range → EndTicks) : Prop where
  left : 0 < p.sign e dual (leftInt xs) a
  right : 0 < p.sign e dual (rightInt xs) b
  cuts : ∀ c ∈ cs, c.index ≠ 0 → CutOK l h c.index (u c.index) (v c.index)
  ranges : ∀ x ∈ merge p.rows, RangeOK l h x.key (a x.key) (b x.key)

theorem integer_sound (p : Plan) (dual : List ℕ) (e : ℕ) (cs : List Cut)
    (k m n l h c step lo hi : ℕ) (lh : l ≤ h) (fit : h ≤ TiltFloor.Y)
    (u v : ℕ → CutTicks) (a b : Range → EndTicks)
    (sign : ∀ x ∈ merge p.rows, Signs x)
    (ok : IntegerProof p dual e cs l h u v (vector k m n l h c step lo hi cs u v) a b) :
    EndpointProof p dual (e/1000) cs l h (fun i => cutBracket (u i) (v i))
      (lines k m n l h c (lo*(step/100:ℝ)) (hi*(step/100:ℝ)) cs
       (fun i => cutBracket (u i) (v i))) (fun j => (a j).column) (fun j => (b j).column) := by
  have ends (x) (hx : x ∈ merge p.rows) := (ok.ranges x hx).ends lh fit
  have both (x) (hx : x ∈ merge p.rows) := And.intro (ends x hx).2.1 (sign x hx)
  rw [← vector_decode]
  constructor
  · rw [(decoded _).1]
    exact p.endpoint_pos _ _ _ a both ok.left
  · rw [(decoded _).2]
    exact p.endpoint_pos _ _ _ b both ok.right
  · exact fun z hz ne => (ok.cuts z hz ne).cut lh fit
  · exact ends

end
end RadiusCollect
#print axioms RadiusCollect.integer_sound

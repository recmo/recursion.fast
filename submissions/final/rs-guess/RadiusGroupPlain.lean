import RadiusGroupLocal

namespace RadiusCollect
open RadiusHistory
noncomputable section

/-- A leaf reached by the root decision alone, with no paid trials. -/
structure Plain where
  lo : ℕ
  hi : ℕ
  low : Bool
  s : ℕ
  f : ℕ
  x : ℕ
  y : ℕ
  t : ℕ

namespace Plain
variable (p : Plain)

def dual := [p.s,p.f,p.x,p.y,p.t]

def amount (step cut : ℕ) (s f x y a b : ℤ) :=
  p.s*s+p.f*f+p.x*(x-p.hi*(step:ℤ)*100000)+p.y*(p.lo*(step:ℤ)*100000-y)+
    p.t*(if p.low then a-cut else (cut:ℤ)-b)

def ok (k m n c step cut l h : ℕ) :=
  let e := Band.columns k m l h
  let z := TiltFloor.columns c l h
  decide (l < h) && decide (h ≤ TiltFloor.Y) &&
    decide (0 < p.amount step cut (Site.support m n l h l) (Site.freq k m l)
      e.ll e.ul z.lowerLeft z.upperLeft) &&
    decide (0 < p.amount step cut (Site.support m n l h h) (Site.freq k m h)
      e.lh e.uh z.lowerRight z.upperRight)

def dummy (_ : ℕ) : Bracket := ⟨⟨0,0⟩,⟨0,0⟩⟩
def blank (_ : Range) : Column := ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩,0⟩

theorem positive (step cut : ℕ) (s f x y a b : ℤ)
    (test : 0 < p.amount step cut s f x y a b) :
    0 < 100*(p.s*TiltFloor.score s + (p.f*TiltFloor.score f +
      (p.x*(TiltFloor.score x - p.hi*(step/100:ℝ)) +
      (p.y*(p.lo*(step/100:ℝ) - TiltFloor.score y) +
      (p.t*(if p.low then TiltFloor.score a-cut/(10^7:ℝ)
        else cut/(10^7:ℝ)-TiltFloor.score b)+0))))) + (↑(0:ℤ):ℝ) + 0 := by
  have t := Int.cast_lt (R:=ℝ) |>.mpr test
  unfold amount at t
  unfold TiltFloor.score TiltFloor.P
  cases h : p.low <;> simp only [h,↓reduceIte,Bool.false_eq_true] at t ⊢ <;>
    push_cast at t ⊢ <;> linarith only [t]

theorem proof (k m n c step cut l h : ℕ) (eta : ℝ)
    (test : p.ok k m n c step cut l h = true) :
    l < h ∧ h ≤ TiltFloor.Y ∧
    EndpointProof ⟨0,[]⟩ p.dual eta [⟨0,cut,p.low⟩] l h dummy
      (lines k m n l h c (p.lo*(step/100:ℝ)) (p.hi*(step/100:ℝ))
        [⟨0,cut,p.low⟩] dummy) blank blank := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨a,b⟩,left⟩,right⟩ := test
  refine ⟨a,b,?_,?_,?_,?_⟩
  · have pos := p.positive _ _ _ _ _ _ _ _ left
    cases z : p.low <;> simp only [z,↓reduceIte,Bool.false_eq_true] at pos <;>
      simp only [lines,cutLine,↓reduceIte,Bool.false_eq_true,List.map_cons,List.map_nil] <;> exact pos
  · have pos := p.positive _ _ _ _ _ _ _ _ right
    cases z : p.low <;> simp only [z,↓reduceIte,Bool.false_eq_true] at pos <;>
      simp only [lines,cutLine,↓reduceIte,Bool.false_eq_true,List.map_cons,List.map_nil] <;> exact pos
  · simp
  · simp [merge]

def inspect (P : ℕ → ℕ → Bool) (i : ℕ) : RadiusCover.Tree → ℕ → ℕ → Bool
  | .stop mask,l,h => !mask.testBit i || P l h
  | .fork mask a b,l,h => (!mask.testBit i || P l h) &&
    inspect P i a l ((l+h)/2) && inspect P i b ((l+h)/2) h

theorem inspect_sound (P : ℕ → ℕ → Bool) (i : ℕ) (tree : RadiusCover.Tree)
    (l h : ℕ) (test : inspect P i tree l h = true) :
    RadiusCover.localProofs (fun l h j => i = j → P l h = true) tree l h := by
  induction tree generalizing l h with
  | stop m =>
    intro j hj eq
    subst j
    simpa [inspect,hj] using test
  | fork m a b ia ib =>
    simp only [inspect,Bool.and_eq_true] at test
    rw [RadiusCover.localProofs]
    refine ⟨?_,ia _ _ test.1.2,ib _ _ test.2⟩
    intro j hj eq
    subst j
    simpa [hj] using test.1.1

end Plain
end
end RadiusCollect
#print axioms RadiusCollect.Plain.proof

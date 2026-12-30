import RadiusGroupInputs

namespace RadiusCollect
open RadiusHistory RadiusHistory.Band RadiusChord RadiusShorten.Grouped
noncomputable section

structure Bracket where
  lower : Line
  upper : Line

def Bracket.holds (q : Bracket) (t y : ℝ) :=
  q.lower.atT t ≤ y ∧ y ≤ q.upper.atT t

def tiltBracket (c l h : ℕ) :=
  let e := TiltFloor.columns c l h
  Bracket.mk (pair e.lowerLeft e.lowerRight) (pair e.upperLeft e.upperRight)

def tailBracket (i : ℕ) (l h : ℝ) :=
  let e := err2 l h i i
  let g := 3*err3 l h i i
  Bracket.mk ⟨nextHit i l-e,nextHit i h-e⟩ ⟨nextHit i l+g,nextHit i h+g⟩

theorem tail_correct {l h t : ℝ} (w : Window l h t) (i : ℕ) :
    (tailBracket i l h).holds t (nextHit i (mix t l h)) := by
  obtain ⟨a,b⟩ := (errors w (le_refl i) (le_refl i)).2.1
  dsimp only [tailBracket,Bracket.holds,Line.atT,residual] at *
  constructor
  · unfold mix at *
    linarith only [a]
  · unfold mix at *
    linarith only [b]

def cutLine (tilt : Bracket) (tails : ℕ → Bracket) (c : Cut) :=
  let e := if c.index = 0 then tilt else tails c.index
  let z := c.threshold/(10^7:ℝ)
  if c.low then e.lower.offset z else e.upper.reverse z

theorem cuts_sound (d : ℕ) (cs : List Cut) (tilt : Bracket) (tails : ℕ → Bracket)
    (t y : ℝ) (root : tilt.holds t (y*gain (d/1000) y))
    (ok : ∀ c ∈ cs, c.index ≠ 0 → (tails c.index).holds t (nextHit c.index y)) :
    directed t (cs.map (cutLine tilt tails)) (cs.map (Data.cutValue d y)) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    refine List.Forall₂.cons ?_ (ih fun a ha => ok a (List.mem_cons_of_mem _ ha))
    have valid :
        (if c.index = 0 then tilt else tails c.index).holds t
          (if c.index = 0 then y*gain (d/1000) y else nextHit c.index y) := by
      split
      · exact root
      · exact ok c (List.mem_cons_self ..) (by assumption)
    dsimp only [cutLine,Data.cutValue]
    split
    · exact Line.off_le valid.1 _
    · exact Line.rev_le valid.2 _

end
end RadiusCollect
#print axioms RadiusCollect.cuts_sound

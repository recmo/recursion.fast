import RadiusGroupLeaf

namespace RadiusShorten.Grouped
open RadiusHistory RadiusChord RadiusSlotWord Finset
noncomputable section

/-- All information about a site used by the grouped score. -/
structure Data where
  y : ℝ
  eta : ℝ
  inputs : List ℝ

namespace Data
variable (d : Data)

def one (n : ℕ) := 1-(1-d.y)^n
def two (n : ℕ) := d.one n - n*d.y*(1-d.y)^(n-1)

def dot : List Correction → ℝ
  | [] => 0
  | c::cs => c.coefficient*(d.inputs[c.input]?).getD 0 + dot cs

def clip {κ : Type} [Fintype κ] (s : RadiusChord.Shape) (rows : List Row)
    (word : ℕ) (u : κ → ℝ) :=
  let slot := unpackSlot word
  let q := choosePoly rows ((s.k:ℝ)/s.m) ((s.eta:ℝ)/1000) slot.shape
  quadraticSum u q (slot.center/(RadiusSlotWord.D:ℝ)) (d.dot slot.plus/RadiusSlotWord.D) (d.dot slot.minus/RadiusSlotWord.D)
    d.eta (d.y/(1-d.y))

def group (s : RadiusChord.Shape) (rows : List Row)
    (f rank start : ℕ) (g : Bid) (tail : ℤ) (w1 w2 : ℕ) :=
  let x := fun i : Fin g.count => d.one (start+i.val)
  let y := fun i : Fin g.count => d.two (start+i.val)
  s.m * (linearSite g f tail x y +
    (-biasedLog rank-scaledLog f)*d.clip s rows w1 x +
    money (g.second s.k f)*d.clip s rows w2 y)

variable {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)
    (C : List (ι → ℝ)) (j : ι)

def atSite : Data :=
  ⟨P.polynomial.law.y j,P.polynomial.law.eta,C.map (fun x => x j)⟩

theorem dot_eq (cs : List Correction) :
    (atSite P C j).dot cs = Band.combine (correctionTerms C cs) j := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [dot,ih]
    simp only [atSite,correctionTerms,List.map_cons,Band.combine,List.getElem?_map]
    cases C[c.input]? <;> rfl

theorem group_eq (s : RadiusChord.Shape) (rows : List Row) (f rank start : ℕ)
    (g : Bid) (tail : ℤ) (w1 w2 : ℕ) (size : P.m = s.m) :
    (atSite P C j).group s rows f rank start g tail w1 w2 =
      scoreSite g f tail P s.k rank start
        (clipSite P s rows g start 1 (adjust C w1))
        (clipSite P s rows g start 2 (adjust C w2)) j := by
  simp only [group,clip,dot_eq,scoreSite,clipSite,adjust,size,Law.tail_one,Law.tail_two]
  rfl

variable {γ : Type} (bid : γ → Bid) (w1 w2 : γ → ℕ)
    (s : RadiusChord.Shape) (rows : List Row) (f rank : ℕ)

def groups : ℕ → List γ → ℝ
  | _, [] => 0
  | start, g::gs =>
      d.group s rows f rank start (bid g) (totalMiss (gs.map bid)) (w1 g) (w2 g) +
        groups (start+(bid g).count) gs

theorem groups_eq (gs : List γ) (start : ℕ) (size : P.m = s.m) :
    (atSite P C j).groups bid w1 w2 s rows f rank start gs =
      foldSite P bid (fun g => adjust C (w1 g)) (fun g => adjust C (w2 g))
        s rows f rank start gs j := by
  induction gs generalizing start with
  | nil => rfl
  | cons g gs ih =>
    rw [groups,foldSite,group_eq P C j _ _ _ _ _ _ _ _ _ size,ih]

end Data
end
end RadiusShorten.Grouped
#print axioms RadiusShorten.Grouped.Data.groups_eq

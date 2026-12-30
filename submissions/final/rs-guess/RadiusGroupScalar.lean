import RadiusGroupData

namespace RadiusShorten.Grouped.Data
open RadiusHistory RadiusHistory.Band Finset
noncomputable section

def cutValue (d : ℕ) (y : ℝ) (c : Cut) :=
  let v := if c.index = 0 then y * gain (d/1000) y
    else 1-(1-y)^c.index-c.index*y*(1-y)^(c.index-1)
  let b := c.threshold/(10^7:ℝ)
  if c.low then v-b else b-v

def make (k m A B d : ℕ) (p l h : ℝ) (cs : List Cut) (y : ℝ) : Data :=
  let a := (k:ℝ)/m
  let x := clamped a (1/10^10) y
  ⟨y,(B:ℝ)/A,[p/y-1,y-a,x-h,l-x] ++ cs.map (cutValue d y)⟩

def dualValue : List (ℕ × ℝ) → ℝ
  | [] => 0
  | (n,x)::xs => n*x + dualValue xs

theorem dual_eq {ι : Type} (j : ι) (dual : List ℕ) (xs : List (ι → ℝ)) :
    dualValue (dual.zip (xs.map (fun x => x j))) = RadiusHistory.Band.combine (dual.zip xs) j := by
  induction dual generalizing xs with
  | nil => simp [dualValue,RadiusHistory.Band.combine]
  | cons n ns ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.map_cons,List.zip_cons_cons,dualValue,RadiusHistory.Band.combine,ih]

variable {α ι : Type} [Fintype α] [Fintype ι] {s : α → Finset ι}
    {m A B : ℕ} (P : Peak s m A B Set.univ)

set_option maxRecDepth 4096 in
theorem make_eq (k d : ℕ) (p l h : ℝ) (cs : List Cut) (j : ι) :
    make k m A B d p l h cs (P.y j) =
      atSite P.main (constraints P k d p l h cs) j := by
  have y : P.main.polynomial.law.y = P.y := P.main_y
  have cut (c : Cut) : cutValue d (P.y j) c = cutFn P d c j := by
    simp only [cutValue,cutFn]
    split <;> split <;> simp [below,above,tilt,Law.tail_two,y]
  simp only [make,atSite,y,constraints,List.map_append,List.map_cons,List.map_nil,
    List.map_map,Function.comp_def,← cut,above,below]
  rfl

def fixed (n m k f rank t empty : ℕ) (cap : Limits) (δ : ℝ) :=
  n * biasedLog empty - (-biasedLog rank*k+7)*(t-1:ℕ) - 280 -
    (money cap.span + (-biasedLog rank-scaledLog f) + money cap.clip)*m*t.choose 2*δ

def trial {γ : Type} (d : Data) (bid : γ → Bid) (w1 w2 : γ → ℕ)
    (shape : RadiusChord.Shape) (rows : List RadiusChord.Row)
    (n f rank t empty : ℕ) (cap : Limits) (δ : ℝ) (gs : List γ) :=
  (fixed n shape.m shape.k f rank t empty cap δ +
   d.groups bid w1 w2 shape rows f rank 1 gs) / ((t-1:ℕ)*(shape.k:ℝ))

theorem trial_eq {γ : Type} (Q : Maximum α ι) (C : List (ι → ℝ)) (j : ι)
    (bid : γ → Bid) (w1 w2 : γ → ℕ) (shape : RadiusChord.Shape) (rows : List RadiusChord.Row)
    (b : Design) (gs : List γ) (δ : ℝ) (size : Q.m = shape.m) (deg : b.R.p.k = shape.k) :
    (atSite Q C j).trial bid w1 w2 shape rows (Fintype.card ι) b.f b.rank b.t b.emptyLog b.c δ gs =
      trialSite Q bid (fun g => adjust C (w1 g)) (fun g => adjust C (w2 g)) shape rows b gs δ j := by
  rw [trial,trialSite,groups_eq Q C j _ _ _ _ _ _ _ _ _ size,fixed,fixedIncome,size,deg]

end
end RadiusShorten.Grouped.Data
#print axioms RadiusShorten.Grouped.Data.trial_eq

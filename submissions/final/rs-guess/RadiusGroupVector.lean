import RadiusGroupSign

namespace RadiusCollect
open RadiusHistory RadiusHistory.Band
noncomputable section

abbrev Vec := List (ℤ × ℤ)

def decode (v : ℤ × ℤ) := Line.mk (ticks v.1) (ticks v.2)

def leftInt (vs : Vec) (i : ℕ) := ((vs[i]?).map Prod.fst).getD 0
def rightInt (vs : Vec) (i : ℕ) := ((vs[i]?).map Prod.snd).getD 0

theorem decoded (vs : Vec) :
    leftAt (vs.map decode) = asReal (leftInt vs) ∧
    rightAt (vs.map decode) = asReal (rightInt vs) := by
  constructor <;> funext i <;>
    simp only [leftAt,rightAt,asReal,leftInt,rightInt,List.getElem?_map] <;>
    cases vs[i]? <;> simp [decode,ticks]

def cutPair (c l h : ℕ) (u v : ℕ → CutTicks) (z : Cut) :=
  let e := TiltFloor.columns c l h
  let a := if z.index = 0 then ⟨e.lowerLeft,e.upperLeft⟩ else u z.index
  let b := if z.index = 0 then ⟨e.lowerRight,e.upperRight⟩ else v z.index
  if z.low then (a.low-z.threshold,b.low-z.threshold)
  else ((z.threshold:ℤ)-a.high,(z.threshold:ℤ)-b.high)

theorem cut_decode (c l h : ℕ) (u v : ℕ → CutTicks) (z : Cut) :
    decode (cutPair c l h u v z) =
      cutLine (tiltBracket c l h) (fun i => cutBracket (u i) (v i)) z := by
  simp only [decode,cutPair,cutLine]
  split <;> split <;>
    simp only [Line.offset,Line.reverse,tiltBracket,cutBracket,pair,TiltFloor.score,
      TiltFloor.P,ticks,Int.cast_sub,Int.cast_natCast,sub_div] <;> norm_num

def vector (k m n l h c step lo hi : ℕ) (cs : List Cut) (u v : ℕ → CutTicks) : Vec :=
  let e := Band.columns k m l h
  let a : ℤ := lo*step*100000
  let b : ℤ := hi*step*100000
  [(Site.support m n l h l,Site.support m n l h h),
    (Site.freq k m l,Site.freq k m h),(e.ll-b,e.lh-b),(a-e.ul,a-e.uh)] ++
    cs.map (cutPair c l h u v)

theorem vector_decode (k m n l h c step lo hi : ℕ) (cs : List Cut) (u v : ℕ → CutTicks) :
    (vector k m n l h c step lo hi cs u v).map decode =
    lines k m n l h c (lo*(step/100:ℝ)) (hi*(step/100:ℝ)) cs
      (fun i => cutBracket (u i) (v i)) := by
  have eq : decode ∘ cutPair c l h u v =
      cutLine (tiltBracket c l h) (fun i => cutBracket (u i) (v i)) := funext (cut_decode _ _ _ _ _)
  simp only [vector,lines,List.map_append,List.map_map,eq]
  congr 1
  simp only [commonLines,List.map_cons,List.map_nil,decode,pair,Line.offset,Line.reverse,
    ticks,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  unfold TiltFloor.score TiltFloor.P
  push_cast
  congr 2 <;> ring_nf

end
end RadiusCollect
#print axioms RadiusCollect.vector_decode

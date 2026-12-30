import RadiusGroupTickProof

namespace RadiusCollect.Scalar
open RadiusHistory RadiusHistory.Band RangeData
noncomputable section


def validRange (k : Range) := decide (0 < k.start ∧ 0 < k.count)

def cuts (l h x i : ℕ) := cut x i (gap l h i i)
def table (l h x : ℕ) (k : Range) := endTicks x (row l h k)

def passed (p : Plan) (dual : List ℕ) (e : ℕ) (cs : List Cut)
    (k m n l h c step lo hi : ℕ) :=
  let vs := vector k m n l h c step lo hi cs (cuts l h l) (cuts l h h)
  decide (l < h) && decide (h ≤ TiltFloor.Y) &&
    (merge p.rows).all (fun x => validRange x.key) &&
    decide (0 < p.sign e dual (leftInt vs) (table l h l)) &&
    decide (0 < p.sign e dual (rightInt vs) (table l h h))

theorem sound (p : Plan) (dual : List ℕ) (e : ℕ) (cs : List Cut)
    (k m n l h c step lo hi : ℕ) (ok : passed p dual e cs k m n l h c step lo hi = true) :
    l < h ∧ h ≤ TiltFloor.Y ∧
    IntegerProof p dual e cs l h (cuts l h l) (cuts l h h)
      (vector k m n l h c step lo hi cs (cuts l h l) (cuts l h h))
      (table l h l) (table l h h) := by
  simp only [passed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨a,b⟩,rowOk⟩,left⟩,right⟩ := ok
  refine ⟨a,b,left,right,?_,?_⟩
  · intro z _ _
    let g := gap l h z.index z.index
    exact ⟨g.base,g.two,g.three,gap_ok l h z.index z.index,
      cut_ok l z.index g,cut_ok h z.index g⟩
  · intro x hx
    have test := rowOk x hx
    simp only [validRange,decide_eq_true_eq] at test
    obtain ⟨eq,good⟩ := row_good l h x.key test.1 test.2
    exact ⟨row l h x.key,eq,good,end_ok _ _ good.1,end_ok _ _ good.1⟩

end
end RadiusCollect.Scalar
#print axioms RadiusCollect.Scalar.sound

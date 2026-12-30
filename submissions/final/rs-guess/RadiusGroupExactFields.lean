import RadiusGroupExact

namespace RadiusCollect.Telescope
open RadiusHistory.TiltFloor RadiusBinaryBlocks
noncomputable section

def columns (two : Bool) (x a r : ℕ) : Fields :=
  let v := sums x a r two
  ⟨v.down,v.up,(single x a two).up,(single x (a+r-1) two).down⟩

theorem fields_valid (two : Bool) {x : ℕ} (hx : x ≤ Y) (a r : ℕ) (pos : 0 < r) :
    (columns two x a r).Valid (tailFn two) (coord x) a r := by
  have s := Ratio.enclose ((exact_at hx a r).1 two)
  have f := Ratio.enclose (single_exact hx a two)
  have b := Ratio.enclose (single_exact hx (a+r-1) two)
  rw [show a+r-1+1 = a+r by omega] at b
  have eq (n : ℕ) : nextHit n (coord x) = 1 - (term (coord x) n).mass := by
    simp [nextHit,firstHit,Pair.mass,term,sub_add_eq_sub_sub]
  cases two
  · simp only [tailFn,columns,take,Bool.false_eq_true,↓reduceIte] at s f b ⊢
    constructor
    · rw [first_sum]; exact sub_le_sub_left s.2 _
    · rw [first_sum]; exact sub_le_sub_left s.1 _
    · exact sub_le_sub_left f.2 _
    · exact sub_le_sub_left b.1 _
  · simp only [tailFn,columns,take,↓reduceIte] at s f b ⊢
    constructor
    · rw [next_sum]; exact sub_le_sub_left s.2 _
    · rw [next_sum]; exact sub_le_sub_left s.1 _
    · rw [eq]; exact sub_le_sub_left f.2 _
    · rw [eq]; exact sub_le_sub_left b.1 _

theorem index_valid {x : ℕ} (hx : x ≤ Y) (a r : ℕ) :
    units (wt x a r).down ≤ index (a+1) r (coord x) :=
  (Ratio.enclose (exact_at hx a r).2).1

end
end RadiusCollect.Telescope
#print axioms RadiusCollect.Telescope.fields_valid

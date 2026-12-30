import RadiusGroupPowers

namespace RadiusCollect
open RadiusBinaryBlocks RadiusHistory.TiltFloor Finset

structure Fields where
  low : ℕ
  high : ℕ
  first : ℕ
  last : ℕ

def below (two : Bool) (x : Digits) := if two then x.miss+x.one else x.miss

def fields (two : Bool) (x : ℕ) (a : Option Tree) (r f b : Tree) : Fields :=
  let v := below two (sumDigits x a r)
  ⟨down v, up v (r.len*allowanceAt (length a+r.len)),
    up (below two (power x (some f))) (allowanceAt f.len),
    down (below two (power x (some b)))⟩

noncomputable section

def tailFn (two : Bool) := if two then nextHit else firstHit

structure Fields.Valid (s : Fields) (u : ℕ → ℝ → ℝ) (x : ℝ) (j r : ℕ) : Prop where
  low : (r:ℝ)-units s.high ≤ ∑ i : Fin r, u (j+1+i.val) x
  high : (∑ i : Fin r, u (j+1+i.val) x) ≤ (r:ℝ)-units s.low
  first : 1-units s.first ≤ u (j+1) x
  last : u (j+r) x ≤ 1-units s.last

theorem fields_valid (two : Bool) {x : ℕ} (fit : x ≤ Y) (a : Option Tree) (r f b : Tree)
    (start : f.len = length a+1) (stop : b.len = length a+r.len) :
    (fields two x a r f b).Valid (tailFn two) (coord x) (length a) r.len := by
  have s := sum_decimal fit a r
  have first := power_decimal fit (some f)
  have last := power_decimal fit (some b)
  simp only [length,start,stop] at first last
  have eq (n : ℕ) : nextHit n (coord x) = 1 - (term (coord x) n).mass := by
    simp [nextHit,firstHit,Pair.mass,term,sub_add_eq_sub_sub]
  cases two
  · simp only [tailFn,fields,below,Bool.false_eq_true,↓reduceIte,start]
    constructor
    · rw [first_sum]; exact sub_le_sub_left s.missHigh _
    · rw [first_sum]; exact sub_le_sub_left s.missLow _
    · exact sub_le_sub_left first.missHigh _
    · exact sub_le_sub_left last.missLow _
  · simp only [tailFn,fields,below,↓reduceIte,start]
    constructor
    · rw [next_sum]; exact sub_le_sub_left s.massHigh _
    · rw [next_sum]; exact sub_le_sub_left s.massLow _
    · rw [eq]; exact sub_le_sub_left first.massHigh _
    · rw [eq]; exact sub_le_sub_left last.massLow _

end
end RadiusCollect
#print axioms RadiusCollect.fields_valid

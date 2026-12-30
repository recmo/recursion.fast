import RadiusLiteral

namespace RadiusCollect.Literal
open RadiusHistory RadiusHistory.Band Scalar Scalar.FastTable
noncomputable section

def term (x : ℕ × Terms) : Term :=
  let s := RadiusSlotWord.unpackSlot x.1
  ⟨Fast.neg x.2.spread,Fast.neg x.2.square,s.center,s.plus,s.minus⟩

def side (xs : Bucket) : Side :=
  ⟨(slope xs).toNat,Fast.neg (slope xs),xs.map term⟩

def row (x : Entry) : Row :=
  ⟨x.key,x.diff.toNat,Fast.neg x.diff,side x.one,side x.two⟩

structure Data where
  rows : List Row
  base : ℤ
  dual : List ℕ
  cuts : List Cut
  lo : ℕ
  hi : ℕ

def input (p : Plan) (dual : List ℕ) (cs : List Cut) (lo hi : ℕ) : Data :=
  ⟨(merge p.rows).map row,Fast.base p,dual,cs,lo,hi⟩

theorem debit_side (a : Price) (v : ℕ → ℤ) (r e : ℕ) (xs : Bucket) :
    debit a v r e (side xs) = Fast.debit a v r e xs := by
  simp only [debit,Fast.debit,side,List.foldr_map]
  rfl

theorem loss_row (a : FastTable.Pair) (v : ℕ → ℤ) (e : ℕ) (x : Entry) :
    loss a v e (row x) = Fast.loss a v e x := by
  simp only [loss,Fast.loss,row,debit_side]

theorem positive_rows (p : Plan) (e : ℕ) (dual : List ℕ)
    (v : ℕ → ℤ) (a : Range → FastTable.Pair) :
    positive (Fast.base p) ((merge p.rows).map row) e dual v a = Fast.positive p e dual v a := by
  simp only [positive,Fast.positive,List.foldr_map,loss_row]
  rfl

theorem passed_rows (p : Plan) (dual : List ℕ) (e : ℕ) (cs : List Cut)
    (k m n l h c step lo hi : ℕ) :
    passed (Fast.base p) ((merge p.rows).map row) dual e cs k m n l h c step lo hi =
      Fast.passed p dual e cs k m n l h c step lo hi := by
  simp only [passed,Fast.passed,positive_rows,List.all_map]
  rfl

end
end RadiusCollect.Literal

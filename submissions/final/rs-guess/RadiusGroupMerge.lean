import RadiusGroupIndex

namespace RadiusCollect
open RadiusHistory RadiusChord RadiusShorten.Grouped Finset

structure Range where
  start : ℕ
  count : ℕ
  deriving DecidableEq

structure Entry where
  key : Range
  diff : ℤ
  one : Bucket
  two : Bucket

def singleton (b : Block) : Entry :=
  ⟨⟨b.start,b.bid.count⟩,b.coeffs.diff,[(b.one,b.coeffs.one)],[(b.two,b.coeffs.two)]⟩

def join (x y : Entry) : Entry :=
  ⟨x.key,x.diff+y.diff,x.one++y.one,x.two++y.two⟩

def put (x : Entry) : List Entry → List Entry
  | [] => [x]
  | y::ys => if x.key = y.key then join x y :: ys else y :: put x ys

def merge (bs : List Block) : List Entry :=
  bs.foldr (fun b => put (singleton b)) []

noncomputable section

def Range.first (k : Range) (d : Data) (i : Fin k.count) := d.one (k.start+i.val)
def Range.second (k : Range) (d : Data) (i : Fin k.count) := d.two (k.start+i.val)

def amount (d : Data) (x : Entry) :=
  x.diff * index x.key.start x.key.count d.y +
    priced d (x.key.first d) x.one + priced d (x.key.second d) x.two

theorem single_amount (d : Data) (b : Block) : amount d (singleton b) = value d b := by
  simp only [amount,singleton,priced,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero]
  rfl

private theorem swap_sums (a b c d e f : ℝ) :
    a+b+(c+d)+(e+f) = a+c+e+(b+d+f) := by ring

theorem join_amount (d : Data) (x y : Entry) (h : x.key = y.key) :
    amount d (join x y) = amount d x + amount d y := by
  rcases x with ⟨k,a,b,c⟩
  rcases y with ⟨j,e,f,g⟩
  change k = j at h
  subst j
  unfold join amount
  simp only [Int.cast_add,priced,List.map_append,List.sum_append,add_mul]
  exact swap_sums _ _ _ _ _ _

theorem put_amount (d : Data) (x : Entry) (xs : List Entry) :
    ((put x xs).map (amount d)).sum = amount d x + (xs.map (amount d)).sum := by
  induction xs with
  | nil => simp [put]
  | cons y ys ih =>
    rw [put]
    split
    · rename_i h
      rw [List.map_cons,List.sum_cons,join_amount d x y h,List.map_cons,List.sum_cons,add_assoc]
    · rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,add_left_comm]

theorem merge_amount (d : Data) (bs : List Block) :
    ((merge bs).map (amount d)).sum = (bs.map (value d)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change ((put (singleton b) (merge bs)).map (amount d)).sum = _
    rw [put_amount,single_amount,ih,List.map_cons,List.sum_cons]

end
end RadiusCollect
#print axioms RadiusCollect.merge_amount

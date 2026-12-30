import RadiusGroupPacked
import RadiusGroupSign

namespace RadiusCollect
open RangeData
noncomputable section

/-- An endpoint supplies signed dual columns and one pair of tails per range. -/
structure Point where
  input : ℕ → ℤ
  table : Range → EndTicks

structure LinearTerm where
  coeff : ℤ
  value : Point → ℤ

structure SquareTerm where
  weight : ℕ
  word : ℕ
  count : ℕ
  ticks : Point → Ticks

structure Formula where
  fixed : ℤ
  linear : List LinearTerm
  squares : List SquareTerm

namespace Formula

def charge (p : Point) (x : SquareTerm) :=
  (x.weight:ℤ)*(residualInt (x.ticks p) p.input x.count x.word)^2

def eval (p : Point) (q : Formula) :=
  10^12*(q.fixed+(q.linear.map fun x => x.coeff*x.value p).sum) -
    (q.squares.map (charge p)).sum

def add (a b : Formula) : Formula :=
  ⟨a.fixed+b.fixed,a.linear++b.linear,a.squares++b.squares⟩

theorem eval_add (p : Point) (a b : Formula) :
    eval p (add a b) = eval p a + eval p b := by
  simp only [eval,add,List.map_append,List.sum_append]
  ring

def sum {α : Type} (f : α → Formula) : List α → Formula
  | [] => ⟨0,[],[]⟩
  | x::xs => add (f x) (sum f xs)

theorem eval_sum {α : Type} (f : α → Formula) (p : Point) (xs : List α) :
    eval p (sum f xs) = (xs.map (fun x => eval p (f x))).sum := by
  induction xs with
  | nil => simp [sum,eval]
  | cons x xs ih => rw [sum,eval_add,ih,List.map_cons,List.sum_cons]

def squaresOf (a : Point → Ticks) (r : ℕ) (x : ℕ × Terms) : List SquareTerm :=
  if x.2.square = 0 then [] else [⟨(-x.2.square).toNat,x.1,r,a⟩]

theorem square_charge (p : Point) (a : Point → Ticks) (r : ℕ) (x : ℕ × Terms)
    (ok : x.2.square ≤ 0) :
    ((squaresOf a r x).map (charge p)).sum =
    -x.2.square*(residualInt (a p) p.input r x.1)^2 := by
  unfold squaresOf
  split
  · rename_i h; simp [h]
  · simp [charge,Int.toNat_of_nonneg (neg_nonneg.mpr ok)]

def debit (e : ℕ) (a : Ticks) : ℤ := a.scatter+(e:ℤ)*10000*a.history

def costs (e r : ℕ) (a : Point → Ticks) (xs : Bucket) : Formula :=
  ⟨(xs.map fun x => x.2.fixed*10^14).sum,
    [⟨(xs.map fun x => x.2.spread).sum, fun p => debit e (a p)⟩],
    xs.flatMap (squaresOf a r)⟩

theorem eval_costs (p : Point) (e r : ℕ) (a : Point → Ticks) (xs : Bucket)
    (ok : ∀ x ∈ xs, x.2.spread ≤ 0 ∧ x.2.square ≤ 0) :
    eval p (costs e r a xs) = (xs.map (costInt (a p) p.input r e)).sum := by
  induction xs with
  | nil => simp [costs,eval]
  | cons x xs ih =>
    specialize ih fun y hy => ok y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons,List.sum_cons,← ih]
    simp only [eval,costs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.flatMap_cons,List.map_append,List.sum_append,
      square_charge p a r x (ok x (List.mem_cons_self ..)).2,debit,costInt]
    ring

end Formula
end
end RadiusCollect
#print axioms RadiusCollect.Formula.eval_costs

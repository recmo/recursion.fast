import RadiusGroupFormula

namespace RadiusCollect.Formula
open RangeData
noncomputable section

def term (c : ℤ) (x : Point → ℤ) : Formula := ⟨0,[⟨c,x⟩],[]⟩

theorem eval_term (p : Point) (c : ℤ) (x : Point → ℤ) :
    eval p (term c x) = 10^12*c*x p := by
  simp [eval,term,mul_assoc]

def bucket (e r : ℕ) (a : Point → Ticks) (xs : Bucket) : Formula :=
  add (term (slope xs*10^7) (fun p => if 0 ≤ slope xs then (a p).bot else ((a p).tip:ℤ)))
    (costs e r a xs)

theorem eval_bucket (p : Point) (e r : ℕ) (a : Point → Ticks) (xs : Bucket)
    (ok : ∀ x ∈ xs, x.2.spread ≤ 0 ∧ x.2.square ≤ 0) :
    eval p (bucket e r a xs) = quoteInt (a p) p.input r e xs := by
  rw [bucket,eval_add,eval_term,eval_costs _ _ _ _ _ ok]
  unfold quoteInt
  ring

def entry (e : ℕ) (x : Entry) : Formula :=
  add (add (term (x.diff*10^7) (fun p => (p.table x.key).idx))
    (bucket e x.key.count (fun p => (p.table x.key).one) x.one))
    (bucket e x.key.count (fun p => (p.table x.key).two) x.two)

theorem eval_entry (p : Point) (e : ℕ) (x : Entry) (ok : Signs x) :
    eval p (entry e x) = entryInt (p.table x.key) p.input e x := by
  rw [entry,eval_add,eval_add,eval_term,eval_bucket _ _ _ _ _ ok.2.1,
    eval_bucket _ _ _ _ _ ok.2.2]
  unfold entryInt
  ring

def dual : List ℕ → ℕ → Formula
  | [],_ => ⟨0,[],[]⟩
  | c::cs,i => add (term (100*c*10^7) (fun p => p.input i)) (dual cs (i+1))

theorem eval_dual (p : Point) (cs : List ℕ) (i : ℕ) :
    eval p (dual cs i) = 100*dualInt cs (fun j => p.input (i+j))*10^19 := by
  induction cs generalizing i with
  | nil => simp [eval,dual,dualInt]
  | cons c cs ih =>
    rw [dual,eval_add,eval_term,ih,dualInt]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    ring

def compile (plan : Plan) (e : ℕ) (cs : List ℕ) : Formula :=
  add (add (dual cs 0) ⟨plan.fixed*10^14,[],[]⟩) (sum (entry e) (merge plan.rows))

theorem eval_compile (p : Point) (plan : Plan) (e : ℕ) (cs : List ℕ)
    (ok : ∀ x ∈ merge plan.rows, Signs x) :
    eval p (compile plan e cs) = plan.sign e cs p.input p.table := by
  have he : (merge plan.rows).map (fun x => eval p (entry e x)) =
      (merge plan.rows).map (fun x => entryInt (p.table x.key) p.input e x) :=
    List.map_congr_left (fun x hx => eval_entry p e x (ok x hx))
  rw [compile,eval_add,eval_add,eval_dual,eval_sum,he]
  simp only [eval,Plan.sign,List.map_nil,List.sum_nil,Nat.zero_add]
  ring

end
end RadiusCollect.Formula
#print axioms RadiusCollect.Formula.eval_compile

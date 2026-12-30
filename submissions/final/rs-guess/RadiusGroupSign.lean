import RadiusGroupAmount

namespace RadiusCollect
open RangeData
noncomputable section

def entryInt (a : EndTicks) (v : ℕ → ℤ) (e : ℕ) (x : Entry) :=
  x.diff*a.idx*10^19 + quoteInt a.one v x.key.count e x.one +
    quoteInt a.two v x.key.count e x.two

theorem entry_bound (a : EndTicks) (v : ℕ → ℤ) (e : ℕ) (x : Entry)
    (pos : 0 < x.key.count) (sign : Signs x) :
    (entryInt a v e x:ℝ) ≤ 10^26*a.column.atEntry (asReal v) (e/1000) x := by
  dsimp only [entryInt,EndTicks.column,Column.atEntry]
  rw [Int.cast_add,Int.cast_add,mul_add,mul_add]
  refine add_le_add (add_le_add ?_ (quote_bound _ _ _ _ _ pos sign.2.1))
    (quote_bound _ _ _ _ _ pos sign.2.2)
  unfold ticks
  push_cast
  exact le_of_eq (by ring)

def dualInt : List ℕ → (ℕ → ℤ) → ℤ
  | [], _ => 0
  | c::cs, v => c*v 0 + dualInt cs (fun i => v (i+1))

theorem dual_exact (cs : List ℕ) (v : ℕ → ℤ) :
    dualPay cs (asReal v) = ticks (dualInt cs v) := by
  induction cs generalizing v with
  | nil => simp [dualPay,dualInt,ticks]
  | cons c cs ih =>
    rw [dualPay,dualInt,show (fun i => asReal v (i+1)) = asReal (fun i => v (i+1)) from rfl,ih]
    simp only [ticks,asReal,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring

def Plan.sign (p : Plan) (e : ℕ) (dual : List ℕ) (v : ℕ → ℤ) (a : Range → EndTicks) :=
  100*dualInt dual v*10^19+p.fixed*10^26+
    ((merge p.rows).map (fun x => entryInt (a x.key) v e x)).sum

theorem Plan.endpoint_pos (p : Plan) (e : ℕ) (dual : List ℕ)
    (v : ℕ → ℤ) (a : Range → EndTicks)
    (ok : ∀ x ∈ merge p.rows, 0 < x.key.count ∧ Signs x)
    (test : 0 < p.sign e dual v a) :
    0 < p.endpoint (e/1000) dual (asReal v) (fun k => (a k).column) := by
  have t := Int.cast_lt (R:=ℝ) |>.mpr test
  rw [Int.cast_zero,Plan.sign,Int.cast_add,Int.cast_add] at t
  have s := sum_bound (fun x : Entry => entryInt (a x.key) v e x)
    (fun x => (a x.key).column.atEntry (asReal v) (e/1000) x) (merge p.rows)
    (fun x hx => entry_bound _ _ _ _ (ok x hx).1 (ok x hx).2)
  unfold endpoint subtotal
  rw [dual_exact,ticks]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at t
  linarith only [t,s]

end
end RadiusCollect
#print axioms RadiusCollect.Plan.endpoint_pos

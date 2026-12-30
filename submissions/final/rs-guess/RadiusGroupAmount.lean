import RadiusGroupSquare

namespace RadiusCollect
noncomputable section

def costInt (a : Ticks) (v : ℕ → ℤ) (r e : ℕ) (x : ℕ × Terms) :=
  x.2.fixed*10^26 + x.2.spread*(a.scatter+(e:ℤ)*10000*a.history)*10^12 +
    x.2.square*(residualInt a v r x.1)^2

def quoteInt (a : Ticks) (v : ℕ → ℤ) (r e : ℕ) (xs : Bucket) :=
  let c := slope xs
  c*(if 0 ≤ c then a.bot else (a.tip:ℤ))*10^19 + (xs.map (costInt a v r e)).sum

theorem cost_bound (a : Ticks) (v : ℕ → ℤ) (r e : ℕ) (x : ℕ × Terms)
    (pos : 0 < r) (sign : x.2.square ≤ 0) :
    (costInt a v r e x:ℝ) ≤ 10^26*cost a.projection (asReal v) r (e/1000) x := by
  have p : 0 ≤ a.projection.radius (asReal v) x.1 r := le_max_left _ _
  have q := pow_le_pow_left₀ (mul_nonneg (by norm_num) p) (residual_bound a v r x.1 pos) 2
  have h := mul_le_mul_of_nonpos_left q (show (x.2.square:ℝ) ≤ 0 by exact_mod_cast sign)
  simp only [costInt,cost,Terms.real,Projection.debit,Ticks.projection,ticks] at h ⊢
  push_cast at h ⊢
  linarith only [h]

theorem sum_bound {α : Type} (f : α → ℤ) (g : α → ℝ) (xs : List α)
    (ok : ∀ x ∈ xs, (f x:ℝ) ≤ 10^26*g x) :
    (↑(xs.map f).sum:ℝ) ≤ 10^26*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Int.cast_add,mul_add]
    exact add_le_add (ok x (List.mem_cons_self ..)) (ih fun y hy => ok y (List.mem_cons_of_mem _ hy))

theorem quote_bound (a : Ticks) (v : ℕ → ℤ) (r e : ℕ) (xs : Bucket)
    (pos : 0 < r) (sign : ∀ x ∈ xs, x.2.spread ≤ 0 ∧ x.2.square ≤ 0) :
    (quoteInt a v r e xs:ℝ) ≤ 10^26*quote a.projection (asReal v) r (e/1000) xs := by
  dsimp only [quoteInt,quote]
  rw [Int.cast_add,mul_add]
  apply add_le_add _ (sum_bound _ _ xs fun x hx => cost_bound _ _ _ _ _ pos (sign x hx).2)
  split <;> simp only [Ticks.projection,ticks] <;> push_cast <;> exact le_of_eq (by ring)

end
end RadiusCollect
#print axioms RadiusCollect.quote_bound

import RadiusGroupArms

namespace RadiusCollect
open RadiusHistory RadiusChord RadiusShorten.Grouped Finset
noncomputable section

abbrev Bucket := List (ℕ × Terms)

def slope (xs : Bucket) := (xs.map (fun x => x.2.linear)).sum

def priced (d : Data) {κ : Type} [Fintype κ] (u : κ → ℝ) (xs : Bucket) :=
  (xs.map (fun x => evaluate d u x.1 x.2)).sum

def cost (a : Projection) (v : ℕ → ℝ) (r : ℕ) (eta : ℝ) (x : ℕ × Terms) :=
  x.2.real 0 (a.debit eta) ((a.radius v x.1 r)^2)

def quote (a : Projection) (v : ℕ → ℝ) (r : ℕ) (eta : ℝ) (xs : Bucket) :=
  let c := slope xs
  c*(if 0 ≤ c then a.low else a.high) + (xs.map (cost a v r eta)).sum

variable {κ : Type} [Fintype κ] {d : Data} {t : ℝ} {v w : ℕ → ℝ}
    {a b : Projection} {u : κ → ℝ}

theorem Encloses.price (bounds : Encloses a b t d.eta (rate d) u)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (inputs : Inputs d t v w) (xs : Bucket)
    (sign : ∀ x ∈ xs, x.2.spread ≤ 0 ∧ x.2.square ≤ 0) :
    mix t (quote a v (Fintype.card κ) d.eta xs) (quote b w (Fintype.card κ) d.eta xs)
      ≤ priced d u xs := by
  let r := Fintype.card κ
  have combined : (slope xs:ℝ)*(∑ i, u i) +
      mix t (xs.map (cost a v r d.eta)).sum (xs.map (cost b w r d.eta)).sum ≤
      priced d u xs := by
    induction xs with
    | nil => simp [priced,slope,mix]
    | cons x xs ih =>
      have s := sign x (List.mem_cons_self ..)
      have e : mix t (cost a v r d.eta x) (cost b w r d.eta x) ≤
          x.2.real 0 (variance u d.eta (rate d)) (debit d u x.1 ^ 2) :=
        terms_bound x.2 s.1 s.2 (by simp [mix]) bounds.var (bounds.arms ht ht' inputs x.1)
      specialize ih (fun y hy => sign y (List.mem_cons_of_mem _ hy))
      simp only [slope,priced,List.map_cons,List.sum_cons,Int.cast_add] at ih ⊢
      unfold mix at *
      unfold evaluate Terms.real rate at *
      linarith only [e,ih]
  apply le_trans _ combined
  unfold quote
  dsimp only
  split
  · rename_i h
    have e := mul_le_mul_of_nonneg_left bounds.low (show (0:ℝ) ≤ slope xs by exact_mod_cast h)
    unfold mix at *
    unfold r at *
    linarith only [e]
  · rename_i h
    have e := mul_le_mul_of_nonpos_left bounds.high
      (show (slope xs:ℝ) ≤ 0 by exact_mod_cast (le_of_not_ge h))
    unfold mix at *
    unfold r at *
    linarith only [e]

end
end RadiusCollect
#print axioms RadiusCollect.Encloses.price

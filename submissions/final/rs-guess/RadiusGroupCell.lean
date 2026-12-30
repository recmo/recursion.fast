import RadiusGroupMerge

namespace RadiusCollect
open RadiusHistory RadiusChord RadiusShorten.Grouped
noncomputable section

structure Column where
  first : Projection
  second : Projection
  index : ℝ

def Column.atEntry (c : Column) (v : ℕ → ℝ) (eta : ℝ) (x : Entry) :=
  x.diff*c.index + quote c.first v x.key.count eta x.one +
    quote c.second v x.key.count eta x.two

def Signs (x : Entry) :=
  0 ≤ x.diff ∧ (∀ z ∈ x.one, z.2.spread ≤ 0 ∧ z.2.square ≤ 0) ∧
    (∀ z ∈ x.two, z.2.spread ≤ 0 ∧ z.2.square ≤ 0)

structure Covers (d : Data) (t : ℝ) (k : Range) (a b : Column) : Prop where
  first : Encloses a.first b.first t d.eta (rate d) (k.first d)
  second : Encloses a.second b.second t d.eta (rate d) (k.second d)
  indexLo : mix t a.index b.index ≤ index k.start k.count d.y

variable {d : Data} {t : ℝ} {v w : ℕ → ℝ}

theorem Covers.pay (ht : 0 ≤ t) (ht' : t ≤ 1) (inputs : Inputs d t v w)
    (x : Entry) (sign : Signs x) {a b : Column} (c : Covers d t x.key a b) :
    mix t (a.atEntry v d.eta x) (b.atEntry w d.eta x) ≤ amount d x := by
  have i := mul_le_mul_of_nonneg_left c.indexLo (show (0:ℝ) ≤ x.diff by exact_mod_cast sign.1)
  have f := c.first.price ht ht' inputs x.one sign.2.1
  have g := c.second.price ht ht' inputs x.two sign.2.2
  simp only [Fintype.card_fin] at f g
  apply le_trans _ (add_le_add (add_le_add i f) g)
  unfold Column.atEntry mix
  exact le_of_eq (by ring)

def subtotal (a : Range → Column) (v : ℕ → ℝ) (eta : ℝ) (xs : List Entry) :=
  (xs.map (fun x => (a x.key).atEntry v eta x)).sum

theorem subtotal_le (ht : 0 ≤ t) (ht' : t ≤ 1) (inputs : Inputs d t v w)
    (a b : Range → Column) (xs : List Entry)
    (ok : ∀ x ∈ xs, Signs x ∧ Covers d t x.key (a x.key) (b x.key)) :
    mix t (subtotal a v d.eta xs) (subtotal b w d.eta xs) ≤ (xs.map (amount d)).sum := by
  induction xs with
  | nil => simp [subtotal,mix]
  | cons x xs ih =>
    obtain ⟨s,c⟩ := ok x (List.mem_cons_self ..)
    have h := c.pay ht ht' inputs x s
    specialize ih fun y hy => ok y (List.mem_cons_of_mem _ hy)
    simp only [subtotal,List.map_cons,List.sum_cons,mix] at ih h ⊢
    linarith only [h,ih]

end
end RadiusCollect
#print axioms RadiusCollect.subtotal_le

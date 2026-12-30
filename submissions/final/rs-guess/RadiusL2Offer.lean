import RadiusL2CloudPrice
import RadiusL2Site

namespace RadiusL2.Numeric
noncomputable section

theorem offer_pair (price : ℝ) (t : ℕ) (rs : List OptionRate) (z : ℝ) :
    pairGain price t z ≤ offer price t rs z := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih => exact le_max_of_le_right ih

theorem offer_star (price : ℝ) (t : ℕ) {rs : List OptionRate} (z : ℝ)
    {r : OptionRate} (h : r ∈ rs) : starGain r.a r.b t z ≤ offer price t rs z := by
  induction rs with
  | nil => simp at h
  | cons a rs ih =>
    rw [offer]
    rcases List.mem_cons.mp h with rfl|e
    · exact le_max_left _ _
    exact le_max_of_le_right (ih e)

namespace Cloud

def payPart (C : Cloud) (x y : ℕ) (i : Fin 3) :=
  let r := C.ps i
  if 0 < x ∧ 0 ≤ r.hit ∧ r.offset C.t ≤ 0 then starPay x y C.t r.hit (r.offset C.t)
  else 0

def pay (C : Cloud) (p : Bool) (x y : ℕ) :=
  let low := divide (pairPay C.t x C.price) y
  if p then max low (max (C.payPart x y 0) (max (C.payPart x y 1) (C.payPart x y 2)))
  else low

variable {C : Cloud} {x y : ℕ} {z : ℝ}

theorem part_le (h : C.valid) (c : Cell x y z) (i : Fin 3) :
    amount (C.payPart x y i) ≤ offer (val C.price) C.t (options h) z/z := by
  have cmp := div_le_div_of_nonneg_right (offer_pair (val C.price) C.t (options h) z) c.pos.le
  unfold payPart
  dsimp only
  split
  · rename_i e
    have mem : Part.rate (h.2.2.2.2.2.2 i) ∈ options h :=
      List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (c.star C.t e.2.1 e.2.2 e.1).trans
      (div_le_div_of_nonneg_right (offer_star _ _ z mem) c.pos.le)
  · apply le_trans _ cmp
    apply le_trans _ (c.pair _ (active h).1)
    apply amount_mono
    have hp := h.2.2.2.2.2.1
    unfold divide pairPay
    exact Int.ediv_nonneg (by positivity) (by positivity)

theorem pay_le (h : C.valid) (c : Cell x y z) (p : Bool) :
    amount (C.pay p x y) ≤ mix (side p) (pairGain (val C.price) C.t z)
      (offer (val C.price) C.t (options h) z)/z := by
  have low := c.pair C.t (active h).1
  cases p
  · simpa only [pay,side,mix,Bool.false_eq_true,↓reduceIte,sub_zero,one_mul,
      zero_mul,add_zero] using low
  simp only [pay,side,mix,↓reduceIte,sub_self,zero_mul,one_mul,zero_add]
  have join {a b : ℤ} {r : ℝ} (ha : amount a ≤ r) (hb : amount b ≤ r) :
      amount (max a b) ≤ r := by
    rcases le_total a b with e|e
    · rwa [max_eq_right e]
    rwa [max_eq_left e]
  exact join (low.trans (div_le_div_of_nonneg_right (offer_pair _ _ _ _) c.pos.le))
    (join (part_le h c 0) (join (part_le h c 1) (part_le h c 2)))

end Cloud
end
end RadiusL2.Numeric
#print axioms RadiusL2.Numeric.Cloud.pay_le

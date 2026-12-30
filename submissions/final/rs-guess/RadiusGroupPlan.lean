import RadiusGroupCell

namespace RadiusCollect
open RadiusHistory RadiusChord RadiusShorten.Grouped

structure Plan where
  fixed : ℤ
  rows : List Block

def plan {γ : Type} (bid : γ → Bid) (w1 w2 : γ → ℕ)
    (s : Shape) (rows : List Row) (w : ℤ) (f rank n t empty N : ℕ)
    (cap : Limits) (gs : List γ) : Plan :=
  let q : ℤ := RadiusShorten.U*↑(t-1:ℕ)*s.k
  ⟨payment w q n s.m s.k f rank t empty N cap,blocks bid w1 w2 s rows w q f rank 1 gs⟩

def combine : List Plan → Plan
  | [] => ⟨0,[]⟩
  | p::ps => let tail := combine ps
             ⟨p.fixed+tail.fixed,p.rows++tail.rows⟩

noncomputable section

def Plan.eval (d : Data) (p : Plan) := (p.fixed:ℝ) + (p.rows.map (value d)).sum

theorem combine_eval (d : Data) (ps : List Plan) :
    (combine ps).eval d = (ps.map (Plan.eval d)).sum := by
  induction ps with
  | nil => simp [combine,Plan.eval]
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    simp only [combine,Plan.eval,List.map_append,List.sum_append,Int.cast_add]
    ring

def dualPay : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | c::cs, v => c*v 0 + dualPay cs (fun i => v (i+1))

theorem dual_le (cs : List ℕ) (xs : List ℝ) (v w : ℕ → ℝ) (t : ℝ)
    (bound : ∀ i, mix t (v i) (w i) ≤ (xs[i]?).getD 0) :
    mix t (dualPay cs v) (dualPay cs w) ≤ Data.dualValue (cs.zip xs) := by
  induction cs generalizing xs v w with
  | nil => simp [dualPay,mix,Data.dualValue]
  | cons c cs ih =>
    cases xs with
    | nil =>
      have h := mul_le_mul_of_nonneg_left (bound 0) (Nat.cast_nonneg c)
      have e := ih [] (fun i => v (i+1)) (fun i => w (i+1)) (fun i => bound (i+1))
      simp only [dualPay,List.zip_nil_right,Data.dualValue,mix,List.getElem?_nil,
        Option.getD_none] at h e ⊢
      linarith only [h,e]
    | cons x xs =>
      have h := mul_le_mul_of_nonneg_left (bound 0) (Nat.cast_nonneg c)
      have e := ih xs (fun i => v (i+1)) (fun i => w (i+1))
        (fun i => by simpa using bound (i+1))
      simp only [dualPay,List.zip_cons_cons,Data.dualValue,mix,List.getElem?_cons_zero,
        Option.getD_some] at h e ⊢
      linarith only [h,e]

def Plan.endpoint (p : Plan) (eta : ℝ) (cs : List ℕ) (v : ℕ → ℝ) (a : Range → Column) :=
  100*dualPay cs v + p.fixed + subtotal a v eta (merge p.rows)

theorem Plan.positive (p : Plan) (d : Data) (cs : List ℕ) (t : ℝ)
    (v w : ℕ → ℝ) (a b : Range → Column) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (inputs : Inputs d t v w)
    (valid : ∀ x ∈ merge p.rows, Signs x ∧ Covers d t x.key (a x.key) (b x.key))
    (left : 0 < p.endpoint d.eta cs v a) (right : 0 < p.endpoint d.eta cs w b) :
    0 < 100*Data.dualValue (cs.zip d.inputs) + p.eval d := by
  have dh := dual_le cs d.inputs v w t inputs
  have sh := subtotal_le ht ht' inputs a b (merge p.rows) valid
  rw [merge_amount] at sh
  have pos : 0 < mix t (p.endpoint d.eta cs v a) (p.endpoint d.eta cs w b) := by
    rcases ht.eq_or_lt with rfl|e
    · simpa [mix] using left
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') left.le) (mul_pos e right)
  unfold mix at dh sh pos
  unfold endpoint at pos
  unfold eval
  linarith only [dh,sh,pos]

end
end RadiusCollect
#print axioms RadiusCollect.Plan.positive

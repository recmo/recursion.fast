import RadiusAuxSum

namespace RadiusHistory.AuxDebit.Floor
open Finset
noncomputable section

variable {ι : Type} (I : Finset ι) (q : ι → Offer) (v : Prices)
    (k m n c b δ d e s l h : ℕ)

def atZero :=
  score I q v k m c b δ d (S*d) 0 (support m n 0 h 0) 0
    0 (totals M h (b-1)).highHit 0 0 (fun _ => 0) (fun _ => 0)

def atGrid (z : ℕ) :=
  let r := fun t => rounded l h z (t-1)
  let D := if 0 ≤ dc I q c s then (r c).lowMarks else (r c).highMarks
  score I q v k m c b δ d e s (support m n l h z) z
    (r c).lowHit (r b).highHit D (r b).lowMarks (fun t => (r t).lowPairs)
    (fun t => (r t).lowMarks)

def check : Bool :=
  if l = 0 then decide (0 < atZero I q v k m n c b δ d h)
  else decide (0 < atGrid I q v k m n c b δ d e s l h l) &&
       decide (0 < atGrid I q v k m n c b δ d e s l h h)

theorem choose_low : 0 ≤ dc I q c s ↔ 0 ≤
    (∑ i ∈ I, (q i).real.left c) - (∑ i ∈ I, (q i).real.J)*slopeReal s := by
  have h : 0 ≤ dc I q c s ↔ 0 ≤ (dc I q c s:ℝ) := by norm_cast
  rw [h,dc_eq,mul_nonneg_iff_of_pos_left sp]
  rfl

theorem positive_of_scaled {z : ℤ} {r : ℝ} (hz : 0 < z)
    (h : (z:ℝ) ≤ (S:ℝ)*M*r) : 0 < r := by
  have hp := mul_pos sp mp
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by exact_mod_cast hz) h) hp.le

theorem check_sound (hm : 0 < m) (hn : 0 < n) (lh : l < h)
    (good : check I q v k m n c b δ d e s l h = true) :
    signs I (fun i => (q i).real) (k/(m:ℝ)) (x δ) (intercept e) (slopeReal s)
      (x d) c b v.real (m/(n:ℝ)) l h := by
  by_cases hl : l = 0
  · rw [check,ite_eq_left hl,decide_eq_true_eq] at good
    rw [signs,ite_eq_left hl]
    have hZ := score_bound_int I q v k m c b δ d (S*d) 0 hm (support m n 0 h 0) 0
      0 (totals M h (b-1)).highHit 0 0 (fun _ => 0) (fun _ => 0) _
      (support_initial m hn (by omega))
    have i : intercept (S*d) = x d := by
      have hs := sp
      have pm := mp
      unfold intercept x
      rw [Nat.cast_mul]
      field_simp
    have r := positive_of_scaled good hZ
    rw [i] at r
    simpa [initial,slopeReal,x,value] using r
  · rw [check,ite_eq_right hl,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at good
    rw [signs,ite_eq_right hl]
    intro z hz
    have hz' : 0 < atGrid I q v k m n c b δ d e s l h z := by
      rcases hz with rfl|rfl
      · exact good.1
      · exact good.2
    unfold atGrid at hz'
    dsimp only at hz'
    have r := positive_of_scaled hz' (score_bound_int I q v k m c b δ d e s hm
      _ _ _ _ _ _ (fun t => (rounded l h z (t-1)).lowPairs)
      (fun t => (rounded l h z (t-1)).lowMarks) _ (support_point m h z hn (Nat.pos_of_ne_zero hl)))
    simp only [choose_low,apply_ite value] at r
    exact r

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.check_sound

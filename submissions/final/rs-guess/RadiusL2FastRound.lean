import RadiusL2FastMask
import RadiusL2Entry

namespace RadiusL2.Numeric
open RadiusShorten RadiusCollect Fast
noncomputable section

def penalty (a b w t m : ℕ) (p : ℤ) : ℤ :=
  -((-p * (w*590*t*(D-a)^m*(b-a)^2*S:ℕ)) / (D^m*101*8*D*a:ℕ))

def Entry.loss (a b : ℕ) : Entry → ℤ
  | .interp w I => penalty a b w I.t (I.t-2) I.price
  | .cloud w C => penalty a b w C.t (C.t-2) C.price
  | .mask w M _ => penalty a b w M.t 0 (M.pair+2*Mask.beta+3*M.clip)

def Entry.extra : Entry → Prop
  | .interp _ I => (2*(U:ℤ) ≤ I.price)
  | .cloud _ C => (2*(U:ℤ) ≤ C.price)
  | .mask _ _ ps => ps.all (fun P => decide (14900000 ≤ P.d)) = true

instance (e : Entry) : Decidable e.extra := by cases e <;> unfold Entry.extra <;> infer_instance

def Bounded (f : ℝ → ℝ → ℝ) (cost : ℕ → ℕ → ℤ) :=
  ∀ (s : Segment) (a b : ℕ), a ≤ b → b ≤ D → s.x = point a → s.y = point b →
    s.mix (s.x*f s.x 0) (s.y*f s.y 0) - s.z*f s.z 0 ≤ s.z*amount (cost a b)

theorem round_le {a b t : ℕ} (ht : 2 ≤ t) (w m : ℕ) {p : ℤ} (hp : 0 ≤ p)
    (s : Segment) (ab : a ≤ b) (bd : b ≤ D) (xa : s.x = point a) (yb : s.y = point b) :
    s.err*(scale w t*590*(val p*(t:ℝ)*(t-1:ℕ)*(1-s.x)^m)) ≤ s.z*amount (penalty a b w t m p) := by
  have ha : 0 < a := by
    by_contra! h
    have := s.hx
    rw [xa,show a = 0 by omega] at this
    simp [point] at this
  have H := dp
  have T : 0 < t-1 := by omega
  have N : 0 ≤ amount (penalty a b w t m p) := by
    apply div_nonneg _ su.le
    rw [penalty,Int.cast_neg,neg_nonneg]
    exact floor_le (by unfold D; positivity) (by
      rw [zero_mul,Int.cast_mul,Int.cast_neg]
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg_nonpos.mpr hp) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right s.z_mem.1 N)
  have x := s.hx
  rw [← div_le_iff₀' x,amount,div_le_div_iff₀ x su,penalty,Int.cast_neg,neg_mul,le_neg,
    ← le_div_iff₀ x]
  apply floor_le (by unfold D; positivity)
  have hu : (0:ℝ) < U := by norm_num [U]
  unfold Segment.err scale val
  rw [xa,yb,point,point]
  push_cast [Nat.cast_sub ab,Nat.cast_sub (ab.trans bd)]
  apply le_of_eq
  rw [show 1-(a:ℝ)/D = ((D:ℝ)-a)/D by field_simp,div_pow]
  field_simp

theorem bounded_score {t : ℕ} (ht : 2 ≤ t) (w m : ℕ) {p : ℤ} (hp : 0 ≤ p)
    {f : ℝ → ℝ} (hf : ∀ s : Segment, s.Good f (val p*(t:ℝ)*(t-1:ℕ)*(1-s.x)^m))
    (base : ℝ) (g : ℝ → ℝ) :
    Bounded (score base (scale w t) f g) (fun a b => penalty a b w t m p) := by
  intro s a b ab bd xa yb
  apply le_trans _ (round_le ht w m hp s ab bd xa yb)
  have eq (x : ℝ) (hx : 0 < x) :
      x*score base (scale w t) f g x 0 = scale w t*(base*x+590*f x) := by
    simp only [score,mix,sub_zero,one_mul,zero_mul,add_zero]
    field_simp
  rw [eq _ s.hx,eq _ (s.hx.trans_le s.xy),eq _ (s.hx.trans_le s.z_mem.1)]
  have G := mul_le_mul_of_nonneg_left (hf s) (scale_nn w t)
  unfold Segment.mix at *
  linarith only [G,congrArg (fun x => scale w t*base*x)
    (show s.z = (1-s.u)*s.x+s.u*s.y from rfl)]

end
end RadiusL2.Numeric

import RadiusL2Clip
import RadiusRepeat

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Law
noncomputable section

variable {α : Type} [Fintype α] {w : α → ℝ}

def budget (x y q u v : ℝ) :=
  2*(u*v) + q/x*spread u + q/y*spread v

theorem pair_increment {x y q b d : ℝ}
    (hx : 0 < x) (hy : 0 < y) (qx : q ≤ x) (qy : q ≤ y)
    (qn : 0 ≤ q) (x1 : x ≤ 1) (y1 : y ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) :
    2*b*d*(q-x*y) ≤ q/x*(b^2*spread x) + q/y*(d^2*spread y) := by
  unfold spread
  rw [show q/x*(b^2*(x*(1-x))) = b^2*(q*(1-x)) by field_simp,
      show q/y*(d^2*(y*(1-y))) = d^2*(q*(1-y)) by field_simp]
  rcases le_total 0 (q-x*y) with h|h
  · linarith only [mul_nonneg h (sq_nonneg (b-d)),
      mul_le_mul_of_nonneg_right qy (mul_nonneg hx.le (sq_nonneg b)),
      mul_le_mul_of_nonneg_right qx (mul_nonneg hy.le (sq_nonneg d))]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
    (add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg qn (sub_nonneg.mpr x1)))
      (mul_nonneg (sq_nonneg _) (mul_nonneg qn (sub_nonneg.mpr y1))))

theorem product (mass : ∑ u, w u = 1) (f g : α → ℝ) (a b c d : ℝ) :
    avg w (fun u => (b*f u+a)*(d*g u+c)) =
    (b*avg w f+a)*(d*avg w g+c) +
      b*d*(avg w (fun u => f u*g u)-avg w f*avg w g) := by
  have e : (fun u => (b*f u+a)*(d*g u+c)) =
      fun u => b*d*(f u*g u) + b*c*f u + a*d*g u + a*c := by
    funext u
    ring
  rw [e,avg_add,avg_add,avg_add,avg_mul,avg_mul,avg_mul,avg_one mass]
  ring

theorem coin_step (mass : ∑ u, w u = 1) (f g : α → ℝ)
    (hf : ∀ u, f u = 0 ∨ f u = 1) (hg : ∀ u, g u = 0 ∨ g u = 1)
    {x y q : ℝ} (ex : avg w f = x) (ey : avg w g = y)
    (eq : avg w (fun u => f u*g u) = q)
    (hx : 0 < x) (hy : 0 < y) (qx : q ≤ x) (qy : q ≤ y)
    (qn : 0 ≤ q) (x1 : x ≤ 1) (y1 : y ≤ 1)
    (a b c d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    avg w (fun u => budget x y q (b*f u+a) (d*g u+c)) ≤
      budget x y q (b*x+a) (d*y+c) := by
  unfold budget
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_mul,product mass,
    coin mass f hf,coin mass g hg,ex,ey,eq]
  linarith only [pair_increment hx hy qx qy qn x1 y1 hb hd]

end
end RadiusL2

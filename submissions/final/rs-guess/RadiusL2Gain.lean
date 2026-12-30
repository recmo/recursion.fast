import RadiusL2MeanFraction

namespace RadiusL2.Numeric
noncomputable section

def signed (z : ℤ) := (z:ℝ)/S

def bonusSq (p : Bool) (v l h : ℤ) : ℤ :=
  if p then 48*590^2*(max 0 (v-h))^2 else 100*590*101*(max 0 (l-v))^2

-- The numerator uses denominator 100·590²·S³·2360·N.
def loss (p : Bool) (v l h w u N : ℤ) : ℤ :=
  let balance := 100*((590*v-101*S)^2+101*590*v*(S-v))
  let spread := 25*590*489*w^2
  let correction := 25*590^2*20399265707270*(4*((S:ℤ)-l)^2+u^2)
  ((balance+spread-bonusSq p v l h)*S+correction)*(2360*N)+2752512*100*590^2*(S:ℤ)^3

def side (p : Bool) : ℝ := if p then 1 else 0
def error (N : ℕ) := (2752512:ℝ)/(4*590*N)
def corrected (N : ℕ) (w u : ℤ) :=
  error N+((1-ratio)*(signed w)^2+cost*(signed u)^2)/4

set_option maxHeartbeats 800000 in
theorem loss_eq (p : Bool) (v l h w u : ℤ) {N : ℕ} (hn : 0 < N) :
    (loss p v l h w u N:ℝ) =
    band (signed v) (side p) (signed l) (signed h) (corrected N w u) *
    (100*590^2*(S:ℝ)^3*(2360*N)) := by
  have pos (x : ℝ) : max 0 (x/S) = max 0 x/S := by
    rw [← max_div_div_right sp.le,zero_div]
  unfold loss band saving corrected error signed
  dsimp only
  rw [← sub_div,← sub_div,pos,pos]
  cases p <;> simp only [bonusSq,side,Bool.false_eq_true,↓reduceIte] <;> push_cast <;>
    norm_num [S,ratio,pivot,cost] <;> field_simp <;> ring

def divisor (N d : ℕ) := 4*d*100*590^2*S^2*(2360*N)
def numerator (p : Bool) (N d : ℕ) (v l h w u : ℤ) :=
  (2*(590*v+101*S)*d*100*590*S^2-(d:ℤ)^2*100*590^2*S^2*D)*(2360*N) -
    D*loss p v l h w u N

theorem numerator_eq (p : Bool) (v l h w u : ℤ) {N d : ℕ} (hn : 0 < N) (hd : 0 < d) :
    (numerator p N d v l h w u:ℝ) =
    gain (signed v) (side p) (signed l) (signed h) (corrected N w u) (point d) *
      S*divisor N d := by
  unfold numerator divisor gain
  push_cast
  rw [loss_eq p v l h w u hn]
  generalize band _ _ _ _ _ = B
  norm_num [signed,S,ratio,point,D]
  field_simp
  ring

end
end RadiusL2.Numeric

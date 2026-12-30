import RadiusL2Gain

namespace RadiusL2.Numeric
open RadiusCollect
noncomputable section

-- Expand the two signed squares once so that almost all intermediate
-- arithmetic uses Nat, which the kernel reduces directly.
def expandedGain (p : Bool) (N d v l h w u : ℕ) : ℕ × ℕ :=
  let bonus := if p then 48*590^2*(v-h)^2 else 100*590*101*(l-v)^2
  let k := 25*590^2*20399265707270
  let a : ℕ := (2*(590*v+101*S)*d*100*590*S^2 + D*((bonus+100*590*101*v*S)*S+k*8*S*l))*2360*N
  let balance := 100*(590*489*v^2+101^2*S^2)+25*590*489*w^2
  let b : ℕ := D*((d^2*100*590^2*S^2+balance*S+k*(4*(S^2+l^2)+u^2))*2360*N+2752512*100*590^2*S^3)
  (a,b)

def evalGain (p : Bool) (N d v l h : ℕ) (w u : ℤ) :=
  let c := expandedGain p N d v l h w.natAbs u.natAbs
  ((c.1:ℤ)-c.2)/(divisor N d:ℤ)

def minGain (a b : ℕ × ℕ) (d : ℕ) : ℤ :=
  ((min (a.1+b.2) (b.1+a.2):ℕ)-(↑(a.2+b.2):ℤ))/(d:ℤ)

theorem minGain_eq (a b : ℕ × ℕ) (d : ℕ) :
    minGain a b d = min (((a.1:ℤ)-a.2)/d) (((b.1:ℤ)-b.2)/d) := by
  unfold minGain
  by_cases hd : d = 0
  · simp [hd]
  rcases le_total (a.1+b.2) (b.1+a.2) with h|h
  · rw [min_eq_left h,show ((↑(a.1+b.2):ℤ)-↑(a.2+b.2)) = (a.1:ℤ)-a.2 by omega]
    symm; apply min_eq_left; apply Int.ediv_le_ediv <;> omega
  · rw [min_eq_right h,show ((↑(b.1+a.2):ℤ)-↑(a.2+b.2)) = (b.1:ℤ)-b.2 by omega]
    symm; apply min_eq_right; apply Int.ediv_le_ediv <;> omega

theorem eval_eq (p : Bool) (N d v l h : ℕ) (w u : ℤ) :
    evalGain p N d v l h w u = numerator p N d v l h w u / (divisor N d:ℤ) := by
  have E (a b : ℕ) : ((a-b:ℕ):ℤ) = max 0 ((a:ℤ)-b) := by omega
  unfold evalGain expandedGain numerator loss bonusSq
  dsimp only
  congr 1
  cases p <;> simp only [Bool.false_eq_true,↓reduceIte] <;> push_cast [E] <;>
    simp only [sq_abs] <;> ring

theorem signed_nat (x : ℕ) : signed x = unit x := by rw [signed,Int.cast_natCast,unit]
theorem signed_sub (x y : ℕ) : signed ((x:ℤ)-y) = unit x-unit y := by
  rw [signed,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_div,unit,unit]

theorem floor_le {n : ℤ} {d : ℕ} (hd : 0 < d) {x : ℝ} (le : (n:ℝ) ≤ x*d) :
    (↑(n/(d:ℤ)):ℝ) ≤ x := by
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < d)).mp
  apply le_trans _ le
  exact_mod_cast Int.ediv_mul_le n (by positivity : (d:ℤ) ≠ 0)

theorem eval_le (p : Bool) {N d : ℕ} (hn : 0 < N) (hd : 0 < d)
    (v l h : ℕ) (w u : ℤ) :
    signed (evalGain p N d v l h w u) ≤
      gain (unit v) (side p) (unit l) (unit h) (corrected N w u) (point d) := by
  have e := numerator_eq p v l h w u hn hd
  rw [signed_nat,signed_nat,signed_nat] at e
  rw [eval_eq]
  exact (div_le_iff₀ sp).mpr (floor_le (by unfold divisor S; positivity) e.le)

theorem side01 (p : Bool) : side p = 0 ∨ side p = 1 := by cases p <;> simp [side]
theorem side_mem (p : Bool) : side p ∈ Set.Icc (0:ℝ) 1 := by cases p <;> norm_num [side]

theorem adjusted {w u : ℤ} {a b e : ℝ} {N : ℕ}
    (aw : a^2 ≤ (signed w)^2) (bu : b^2 ≤ (signed u)^2)
    (eq : e = error N+((1-ratio)*a^2+cost*b^2)/4) :
    e ≤ corrected N w u := by
  rw [eq,corrected]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left aw (by norm_num [ratio]))
      (mul_le_mul_of_nonneg_left bu (by norm_num [cost]))) (by norm_num)) _

theorem rounded_le (p : Bool) {N d : ℕ} (hn : 0 < N) (hd : 0 < d)
    {l h x y : ℕ} {w u : ℤ} {L H v E : ℝ}
    (lo : unit l ≤ L) (hi : H ≤ unit h) (hl : L ≤ 1) (ee : E ≤ corrected N w u)
    (vx : unit x ≤ v) (vy : v ≤ unit y) :
    signed (min (evalGain p N d x l h w u) (evalGain p N d y l h w u)) ≤
      gain v (side p) L H E (point d) := by
  have pd : 0 < point d := by unfold point D; positivity
  have c := Block.round (err:=E) (v:=v) (side_mem p) lo hi hl
  have b : band v (side p) L H E ≤ band v (side p) (unit l) (unit h) (corrected N w u) := by
    unfold band at c ⊢
    linarith only [c,ee]
  have z := band_endpoints vx vy pd (side01 p) (unit l) (unit h) (corrected N w u)
  have f (i j : ℤ) (a : i ≤ j) : signed i ≤ signed j :=
    div_le_div_of_nonneg_right (by exact_mod_cast a) sp.le
  exact (le_min ((f _ _ (min_le_left _ _)).trans (eval_le p hn hd x l h w u))
    ((f _ _ (min_le_right _ _)).trans (eval_le p hn hd y l h w u))).trans
      (z.trans (sub_le_sub_left (div_le_div_of_nonneg_right b (by positivity)) _))

end
end RadiusL2.Numeric
#print axioms RadiusL2.Numeric.rounded_le

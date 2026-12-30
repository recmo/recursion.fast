import RadiusGroupCutTicks

namespace RadiusCollect
noncomputable section

def dotInt (v : ℕ → ℤ) : List RadiusSlotWord.Correction → ℤ
  | [] => 0
  | c::cs => c.coefficient*v c.input + dotInt v cs

def asReal (v : ℕ → ℤ) (i : ℕ) := ticks (v i)

theorem dot_real (v : ℕ → ℤ) (cs : List RadiusSlotWord.Correction) :
    dot (asReal v) cs = ticks (dotInt v cs) := by
  induction cs with
  | nil => simp [dot,dotInt,ticks]
  | cons c cs ih =>
    rw [dot,dotInt,ih]
    simp only [ticks,asReal,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring

def residualInt (a : Ticks) (v : ℕ → ℤ) (r word : ℕ) :=
  let slot := RadiusSlotWord.unpackSlot word
  let z : ℤ := 10*slot.center
  let hi := -((-(a.tip:ℤ))/r)
  let lo := a.bot/r
  max 0 (max ((D:ℤ)*(hi-z)-dotInt v slot.plus) ((D:ℤ)*(z-lo)-dotInt v slot.minus))

theorem signed_div {a b : ℤ} (hb : 0 < (b:ℝ)) :
    (↑(a/b:ℤ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ hb).mpr
  have h : 0 < b := by exact_mod_cast hb
  exact_mod_cast Int.ediv_mul_le a h.ne'

theorem residual_bound (a : Ticks) (v : ℕ → ℤ) (r word : ℕ) (pos : 0 < r) :
    10^13 * a.projection.radius (asReal v) word r ≤ (residualInt a v r word:ℝ) := by
  let slot := RadiusSlotWord.unpackSlot word
  let z : ℤ := 10*slot.center
  let hi := -((-(a.tip:ℤ))/r)
  let lo := a.bot/r
  let x := (D:ℤ)*(hi-z)-dotInt v slot.plus
  let y := (D:ℤ)*(z-lo)-dotInt v slot.minus
  have above : (a.tip:ℝ)/r ≤ hi := by
    have e := signed_div (a:=-(a.tip:ℤ)) (b:=r) (by positivity)
    push_cast at e
    unfold hi
    rw [Int.cast_neg]
    rw [neg_div] at e
    linarith
  have below : (lo:ℝ) ≤ (a.bot:ℝ)/r := by
    simpa [lo] using signed_div (a:=a.bot) (b:=r) (by positivity)
  have nx : (x:ℝ) ≤ (residualInt a v r word:ℝ) := by
    exact_mod_cast (show x ≤ residualInt a v r word from
      le_trans (le_max_left _ _) (le_max_right _ _))
  have ny : (y:ℝ) ≤ (residualInt a v r word:ℝ) := by
    exact_mod_cast (show y ≤ residualInt a v r word from
      le_trans (le_max_right _ _) (le_max_right _ _))
  have nz : 0 ≤ (residualInt a v r word:ℝ) := by
    exact_mod_cast (show 0 ≤ residualInt a v r word from le_max_left _ _)
  change 10^13 * max 0 (max (a.projection.high/r-slot.center/(D:ℝ)-dot (asReal v) slot.plus/D)
    (slot.center/(D:ℝ)-a.projection.low/r-dot (asReal v) slot.minus/D)) ≤ _
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10^13),mul_zero,
    mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10^13)]
  refine max_le nz (max_le (le_trans ?_ nx) (le_trans ?_ ny))
  · simp only [Ticks.projection,dot_real,ticks,x,D,RadiusSlotWord.D,z]
    push_cast
    rw [div_right_comm (a.tip:ℝ) (10^7)]
    linarith only [above]
  · simp only [Ticks.projection,dot_real,ticks,y,D,RadiusSlotWord.D,z]
    push_cast
    rw [div_right_comm (a.bot:ℝ) (10^7)]
    linarith only [below]

end
end RadiusCollect
#print axioms RadiusCollect.residual_bound

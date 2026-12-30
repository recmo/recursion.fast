import RadiusAuxBounds
import RadiusAuxRanges

namespace RadiusHistory.AuxDebit.Floor
noncomputable section

def M : ℕ := 100000000000000
def x (z : ℕ) : ℝ := z/(M:ℝ)
def prior (z n : ℕ) : ℤ :=
  (M:ℤ) - (↑(quick z n * (M+n*z) / M : ℕ) : ℤ)

def floorIndex (a : ℤ) := a.toNat / unit
def ceilIndex (a : ℤ) := ceilDiv a.toNat unit

def first (c l u : ℕ) :=
  if l = 0 then 0 else floorIndex ((totals M l (c-1)).lowHit - prior u (c-2))
def last (c l u : ℕ) :=
  if l = 0 then 1024 else ceilIndex (totals M u (c-1)).highHit
def late (b t l u : ℕ) :=
  if l = 0 then 1024 else ceilIndex (prior u (t-2) - (totals M l (b-1)).lowHit)

theorem mp : 0 < (M:ℝ) := by norm_num [M]

theorem floor_bound {a : ℤ} {y : ℝ} (h : (a:ℝ) ≤ M*y) :
    x (floorIndex a * unit) ≤ max 0 y := by
  apply (div_le_iff₀ mp).mpr
  rw [mul_comm (max _ _)]
  have d : floorIndex a * unit ≤ a.toNat := Nat.div_mul_le_self _ _
  apply le_trans (Nat.cast_le.mpr d)
  rw [← Int.cast_natCast,Int.toNat_eq_max,Int.cast_max,Int.cast_zero]
  exact max_le (h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) mp.le))
    (mul_nonneg mp.le (le_max_left _ _))

theorem ceil_bound {a : ℤ} {y : ℝ} (h : M*y ≤ (a:ℝ)) :
    y ≤ x (ceilIndex a * unit) := by
  apply (le_div_iff₀ mp).mpr
  rw [mul_comm,Nat.cast_mul]
  have d : (a:ℝ) ≤ (a.toNat:ℝ) := by exact_mod_cast Int.self_le_toNat a
  exact h.trans (d.trans (up (by decide : 0 < unit)))

variable {l u c b t : ℕ}

theorem prior_bound {n : ℕ} (hu : u ≤ M) (size : n < 32768) :
    M * hit n (x u) ≤ (prior u n:ℝ) := by
  rw [prior,quick_eq hu size,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact previous_hit (by decide : 0 < M) hu size

theorem hit_cap (hu : u ≤ M) (n : ℕ) : hit n (x u) ≤ 1 := by
  have h : x u ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast hu)
  have hx : 0 ≤ x u := by unfold x; positivity
  exact sub_le_self _ (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr h) _))

theorem early_bounds (hl : l ≤ u) (hu : u ≤ M) (hc : c ≤ 32768) :
    x (first c l u * unit) ≤ max 0 (hit (c-1) (x l) - hit (c-2) (x u)) ∧
    hit (c-1) (x u) ≤ x (last c l u * unit) := by
  by_cases h : l = 0
  · rw [first,last,ite_eq_left h,ite_eq_left h]
    have z : x (0*unit) = 0 := by simp [x]
    have o : x (1024*unit) = 1 := by norm_num [x,unit,M]
    rw [z,o]
    exact ⟨le_max_left _ _, hit_cap hu _⟩
  rw [first,last,ite_eq_right h,ite_eq_right h]
  refine ⟨floor_bound ?_,ceil_bound (enclose (by decide) hu (by omega) (by omega)).hitHi⟩
  rw [Int.cast_sub,mul_sub]
  exact sub_le_sub (enclose (by decide) (hl.trans hu) (by omega) (by omega)).hitLo
    (prior_bound hu (by omega))

theorem late_bound (hl : l ≤ u) (hu : u ≤ M) (hb : b ≤ 32768) (ht : t ≤ 32768) :
    hit (t-2) (x u) - hit (b-1) (x l) ≤ x (late b t l u * unit) := by
  by_cases h : l = 0
  · rw [late,ite_eq_left h]
    have o : x (1024*unit) = 1 := by norm_num [x,unit,M]
    rw [o,h]
    simpa [hit,power,x] using hit_cap hu (t-2)
  rw [late,ite_eq_right h]
  apply ceil_bound
  rw [Int.cast_sub,mul_sub]
  exact sub_le_sub (prior_bound hu (by omega))
    (enclose (by decide) (hl.trans hu) (by omega) (by omega)).hitLo

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.early_bounds
#print axioms RadiusHistory.AuxDebit.Floor.late_bound

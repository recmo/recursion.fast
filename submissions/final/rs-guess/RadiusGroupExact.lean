import RadiusGroupBoundary

namespace RadiusCollect.Telescope
open RadiusHistory.TiltFloor RadiusBinaryBlocks Finset
noncomputable section

structure Ratio where
  num : ℕ
  den : ℕ

def Ratio.Exact (q : Ratio) (v : ℝ) := 0 < q.den ∧ (q.num:ℝ) = v*q.den

def Ratio.down (q : Ratio) := q.num*decimalScale/q.den
def Ratio.up (q : Ratio) := (q.num*decimalScale+q.den-1)/q.den

theorem Ratio.enclose {q : Ratio} {v : ℝ} (h : q.Exact v) :
    units q.down ≤ v ∧ v ≤ units q.up := by
  obtain ⟨pos,eq⟩ := h
  have hp : (0:ℝ) < q.den := by exact_mod_cast pos
  have t := Nat.div_mul_le_self (q.num*decimalScale) q.den
  have u : q.num*decimalScale+q.den-1 < q.up*q.den+q.den := Nat.lt_div_mul_add pos
  have a : q.num*decimalScale ≤ q.up*q.den := by omega
  have b := Nat.cast_le (α:=ℝ) |>.mpr t
  have c := Nat.cast_le (α:=ℝ) |>.mpr a
  change ((↑(q.down*q.den:ℕ)):ℝ) ≤ _ at b
  push_cast at b c
  rw [eq] at b c
  exact ⟨(div_le_iff₀ decimal_pos).mpr ((mul_le_mul_iff_left₀ hp).mp
    (by rw [mul_right_comm v]; exact b)),
    (le_div_iff₀ decimal_pos).mpr ((mul_le_mul_iff_left₀ hp).mp
    (by rw [mul_right_comm v]; exact c))⟩

def sums (x a r : ℕ) (two : Bool) : Ratio :=
  if x = 0 then ⟨r,1⟩ else
    ⟨(if two then B x a r else A x a r).toNat,x*Y^(a+r)⟩

def wt (x a r : ℕ) : Ratio :=
  if x = 0 then ⟨0,1⟩ else ⟨(C x a r).toNat,x*x*Y^(a+r)⟩

def single (x a : ℕ) (two : Bool) : Ratio :=
  ⟨if two then mass x a else miss x a,Y^(a+1)⟩

def take (two : Bool) (p : Pair) : ℝ := if two then p.mass else p.miss

theorem single_exact {x : ℕ} (hx : x ≤ Y) (a : ℕ) (two : Bool) :
    (single x a two).Exact (take two (term (coord x) (a+1))) := by
  have pos : 0 < Y := by decide
  refine ⟨pow_pos pos _,?_⟩
  simp only [single,take,Nat.cast_pow]
  cases two
  · exact (boundary hx a).1
  · exact (boundary hx a).2

theorem to_nat {z : ℤ} {v : ℝ} (e : (z:ℝ) = v) (hv : 0 ≤ v) :
    (z.toNat:ℝ) = v := by
  have h : 0 ≤ z := by exact_mod_cast e.ge.trans' hv
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h,e]

theorem exact_at {x : ℕ} (hx : x ≤ Y) (a r : ℕ) :
    (∀ two, (sums x a r two).Exact (take two (interval (coord x) a r))) ∧
    (wt x a r).Exact (index (a+1) r (coord x)) := by
  have pos : 0 < Y := by decide
  have hp : (0:ℝ) < Y := by exact_mod_cast pos
  by_cases e : x = 0
  · subst x
    simp [Ratio.Exact,sums,wt,coord,RadiusHistory.TiltFloor.coord,take,
      interval,sumPair,term,Pair.mass,index,firstHit,nextHit]
  have px := Nat.pos_of_ne_zero e
  have p : 0 ≤ coord x := by unfold coord RadiusHistory.TiltFloor.coord; positivity
  have h : 0 ≤ 1 - coord x :=
    sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast hx))
  obtain ⟨a₁,a₂,a₃⟩ := exact_sums hx a r
  constructor
  · intro two
    simp only [sums,e,↓reduceIte,Ratio.Exact,Nat.cast_mul,Nat.cast_pow]
    refine ⟨by positivity,?_⟩
    apply to_nat
    · cases two <;> simp only [take,Bool.false_eq_true,↓reduceIte,a₁,a₂,pow_succ]
      all_goals unfold coord RadiusHistory.TiltFloor.coord; field_simp
    · unfold take Pair.mass interval sumPair term
      split <;> positivity
  · simp only [wt,e,↓reduceIte,Ratio.Exact,Nat.cast_mul,Nat.cast_pow]
    refine ⟨by positivity,?_⟩
    apply to_nat
    · rw [a₃,pow_succ _ (a+r)]
      unfold coord RadiusHistory.TiltFloor.coord
      field_simp
    · simp only [index,nextHit,sub_sub_cancel]
      positivity

end
end RadiusCollect.Telescope
#print axioms RadiusCollect.Telescope.exact_at

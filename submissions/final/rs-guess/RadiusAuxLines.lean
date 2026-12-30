import RadiusAuxGrid

namespace RadiusHistory.AuxDebit.Floor
noncomputable section

structure Table (V : ℝ) where
  word : ℕ
  L : ℕ
  pos : 0 < L
  cap : V ≤ 1/(L:ℝ)/4
  ok : validTable word L 1025 = true

namespace Table
variable {V : ℝ} (T : Table V)

def zero := x (entry T.word 0)

theorem test : V ≤ 4*T.zero*T.zero := by
  have a : accepted M T.L 0 (entry T.word 0) = true :=
    (Bool.and_eq_true _ _ |>.mp (at_index T.ok 0 (by decide))).1
  have h := T.cap.trans (scale (by decide) T.pos a)
  simpa [zero,x] using h

def flat : Line V where
  u := 0
  v := 1
  c := T.zero
  s := 0
  slope := le_rfl
  endpoints := by
    intro z hz
    have hz0 : 0 ≤ z := by rcases hz with rfl|rfl <;> norm_num
    have nn : 0 ≤ T.zero := by unfold zero x; positivity
    simp only [zero_mul,sub_zero]
    exact ⟨nn,T.test.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hz0)
      (by positivity))⟩

def secant (i j : ℕ) : Line V :=
  let a := min i (min j 1024)
  let b := min j 1024
  let g := line (by decide) T.pos (table_pair T.ok (show a ≤ b from min_le_right _ _)
    (min_le_right _ _))
  ⟨g.u,g.v,g.c,g.s,g.slope,fun z hz =>
    ⟨(g.endpoints z hz).1,T.cap.trans (g.endpoints z hz).2⟩⟩

theorem start (i j : ℕ) : (T.secant i j).u ≤ x (i*unit) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.mul_le_mul_right _ (min_le_left i (min j 1024)))) mp.le

theorem stop (i j : ℕ) {y : ℝ} (h : y ≤ x (j*unit)) (cap : y ≤ 1) :
    y ≤ (T.secant i j).v := by
  change y ≤ x (min j 1024 * unit)
  rcases le_total j 1024 with a|a
  · rwa [min_eq_left a]
  · rw [min_eq_right a,show x (1024*unit) = 1 by norm_num [x,unit,M]]
    exact cap

theorem intercept (j : ℕ) : (T.secant 0 j).c = T.zero := by
  simp [secant,line,zero,x,M]

theorem cap_s (i j : ℕ) : (T.secant i j).s ≤ 1 := slope_cap

def early (c l u : ℕ) :=
  if l = 0 then T.flat else T.secant (first c l u) (last c l u)
def later (b t l u : ℕ) :=
  if l = 0 ∨ t ≤ b then T.flat else T.secant 0 (late b t l u)

def blocks (c b t l u : ℕ) : Blocks V :=
  ⟨T.early c l u,T.later b t l u,T.zero,by unfold zero x; positivity,T.test⟩

variable {l u c b t : ℕ}

theorem early_range (hl : l ≤ u) (hu : u ≤ M) (hc : c ≤ 32768) :
    (T.early c l u).u ≤ max 0 (hit (c-1) (x l) - hit (c-2) (x u)) ∧
    hit (c-1) (x u) ≤ (T.early c l u).v := by
  unfold early
  split
  · exact ⟨le_max_left _ _, hit_cap hu _⟩
  have e := early_bounds hl hu hc
  exact ⟨(T.start _ _).trans e.1,T.stop _ _ e.2 (hit_cap hu _)⟩

theorem later_range (hl : l ≤ u) (hu : u ≤ M) (hb : b ≤ 32768) (ht : t ≤ 32768) :
    (T.later b t l u).u ≤ 0 ∧
    hit (t-2) (x u) - hit (b-1) (x l) ≤ (T.later b t l u).v := by
  have le : x l ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast hl.trans hu)
  have nn := origin_nonneg (b-1) (by unfold x; positivity : 0 ≤ x l) le
  have cap := (sub_le_self (hit (t-2) (x u)) nn).trans (hit_cap hu _)
  unfold later
  split
  · exact ⟨le_rfl,cap⟩
  exact ⟨(T.start 0 _).trans (by simp [x]),T.stop _ _ (late_bound hl hu hb ht) cap⟩

theorem later_intercept (b t l u : ℕ) : (T.later b t l u).c = T.zero := by
  unfold later
  split
  · rfl
  · exact T.intercept _

theorem later_valid (q : Trial) (side : q.t = c ∨ b ≤ q.t)
    (nn : 0 ≤ q.R ∧ 0 ≤ q.V ∧ 0 ≤ q.J) :
    ({q with r := (T.later b q.t l u).s} : Trial).Valid c b := by
  refine ⟨side,nn.1,nn.2.1,nn.2.2,(T.later _ _ _ _).slope,?_,?_⟩
  · unfold later
    split
    · exact zero_le_one
    · exact T.cap_s _ _
  · intro h
    change (T.later b q.t l u).s = 0
    rw [later,ite_eq_left (.inr h)]
    rfl

end Table
end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.Table.early_range
#print axioms RadiusHistory.AuxDebit.Floor.Table.later_range

import RadiusPairGrid

namespace RadiusHistory.AuxDebit.PairCheck
noncomputable section

variable {V : ℝ} (T : Floor.Table V)

def back (b t l h : ℕ) := if b < t then later b t l h else 0

def blocks (c b t l h : ℕ) : Blocks V :=
  ⟨T.secant (first c l h) (last c h),T.secant 0 (back b t l h),
    T.zero,by unfold Floor.Table.zero Floor.x; positivity,T.test⟩

theorem secant_eq {i j : ℕ} (ij : i ≤ j) (cap : j ≤ 1024) :
    (T.secant i j).s = (rate T.word i j:ℝ)/S ∧
    (T.secant i j).c =
      (↑(S*entry T.word i+rate T.word i j*i*step:ℕ):ℝ)/((S:ℝ)*M) := by
  have eq : rate T.word i j = slopeWord (i*unit) (j*unit) (entry T.word i) (entry T.word j) := by
    unfold slopeWord
    rw [← Nat.sub_mul]
    rfl
  have e : (T.secant i j).s = (rate T.word i j:ℝ)/S := by
    simp only [Floor.Table.secant,min_eq_left cap,min_eq_left ij,line,slope,eq]
    rfl
  refine ⟨e,?_⟩
  have f : (T.secant i j).c =
      (entry T.word i:ℝ)/M+(T.secant i j).s*((↑(i*step:ℕ):ℝ)/M) := by
    simp only [Floor.Table.secant,min_eq_left cap,min_eq_left ij,line]
    rfl
  rw [f,e]
  simp only [Nat.cast_add,Nat.cast_mul]
  have sp : 0 < (S:ℝ) := by norm_num [S]
  have mp := pos
  field_simp

variable {c b t l h : ℕ}

theorem back_cap (lh : l ≤ h) (hm : h ≤ M) (hb : 2 ≤ b) (ht : 2 ≤ t) :
    back b t l h ≤ 1024 := by
  unfold back
  split
  · exact (late_bounds lh hm hb ht).2
  · decide

theorem extra_eq (o : Offer) (lh : l ≤ h) (hm : h ≤ M) (hb : 2 ≤ b) (ht : 2 ≤ o.t) :
    (extra T.word l h b (M^3-(point b l).highDef) o:ℝ) =
      o.j * (S:ℝ) * (T.secant 0 (back b o.t l h)).s := by
  rw [(secant_eq T (Nat.zero_le _) (back_cap lh hm hb ht)).1]
  by_cases lt : b < o.t
  · have eq : extra T.word l h b (M^3-(point b l).highDef) o =
        o.j*rate T.word 0 (back b o.t l h) := by
      rw [extra,Nat.blt_eq.mpr lt,Bool.cond_true,back,ite_eq_left lt]
      rfl
    rw [eq,Nat.cast_mul]
    have sp : 0 < (S:ℝ) := by norm_num [S]
    field_simp
  · have off : rate T.word 0 0 = 0 := by
      change min S (S*(entry T.word 0-entry T.word 0)/((0-0)*step)) = 0
      simp
    simp [extra,Nat.blt_eq,lt,back,off]

theorem covers {α ι : Type} [Fintype α] [Fintype ι] (L : Law α ι) (j : ι)
    (lh : l ≤ h) (hm : h ≤ M) (hc : 2 ≤ c) (hb : 2 ≤ b) (ct : c ≤ t)
    (lo : coord l ≤ L.y j) (hi : L.y j ≤ coord h) :
    (blocks T c b t l h).Covers (fun i => L.tail i 2 j) c b t := by
  have e := early_bounds lh hm hc
  have ph : coord h ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast hm)
  apply range_from_endpoints L j _ ct (by unfold coord; positivity) lo hi ph
  · exact (T.start _ _).trans e.1
  · exact T.stop _ _ e.2 (Floor.hit_cap hm _)
  · intro bt
    have cap := (sub_le_self (hit (t-2) (coord h))
      (nonnegative (lo.trans (hi.trans ph)) (b-1)).1).trans (Floor.hit_cap hm (t-2))
    unfold blocks
    rw [back,ite_eq_left bt]
    exact ⟨(T.start 0 _).trans (by simp [Floor.x]),
      T.stop _ _ (late_bounds lh hm hb (hc.trans ct)).1 cap⟩

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.covers

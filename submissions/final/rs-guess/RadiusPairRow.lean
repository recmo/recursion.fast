import RadiusPairScore

namespace RadiusHistory.AuxDebit.PairCheck
open RadiusChord
noncomputable section

def Row.law (w : Row) (tab l h : ℕ) (x : ℝ) :=
  let a := column l h w.c false
  let b := column l h w.b true
  let i := (M^3-a.l.highDef-a.h.prior)/grid
  let j := index (M^3-a.h.lowDef)
  let s := rate tab i j
  let e := S*entry tab i+s*i*step
  let low := M^3-b.l.highDef
  let sums := total tab l h w.b low w.offers
  score w.support w.cash (w.debt+w.pay*w.c*e+w.p*M) w.y
    (w.early+w.pay*w.c*s) (w.late+sums.hit) (w.pay*(S-s)) sums.marks
    (fun z => (w.offers.map (payment tab l h w.b low z)).sum)
    (fun z => (M:ℝ)^4*Cell.scaled (hit (w.c-1)) z)
    (fun z => -((M:ℝ)^4*Cell.scaled (hit (w.b-1)) z))
    (fun z => (M:ℝ)^3*Cell.scaled (marks (w.c-1)) z)
    (fun z => -((M:ℝ)^3*Cell.scaled (marks (w.b-1)) z)) x

def Row.lengths (w : Row) : Bool :=
  Nat.ble 2 w.c && Nat.ble 2 w.b && w.offers.all (fun o => Nat.ble 2 o.t)

set_option maxHeartbeats 800000 in
theorem checked (C : Cell) (tab l h : ℕ) (w : Row)
    (hl : C.l = coord l) (hh : C.h = coord h) (lh : l ≤ h) (hm : h ≤ M)
    (sizes : w.lengths = true) (ok : check tab w l h = true) :
    0 < w.law tab l h C.y := by
  simp only [Row.lengths,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at sizes
  have hc := hit_weighted C l h hl hh lh hm (w.c-2)
  have hb := hit_weighted C l h hl hh lh hm (w.b-2)
  have dc := trial_columns C l h hl hh lh hm (w.c-2)
  have db := trial_columns C l h hl hh lh hm (w.b-2)
  simp only [Nat.sub_add_cancel sizes.1.1,show w.c-2+1 = w.c-1 by omega] at hc dc
  simp only [Nat.sub_add_cancel sizes.1.2,show w.b-2+1 = w.b-1 by omega] at hb db
  let a := column l h w.c false
  let b := column l h w.b true
  let i := (M^3-a.l.highDef-a.h.prior)/grid
  let j := index (M^3-a.h.lowDef)
  let s := rate tab i j
  let e := S*entry tab i+s*i*step
  let low := M^3-b.l.highDef
  let sums := total tab l h w.b low w.offers
  have main := offers C tab l h w.b low w.offers hl hh lh hm sizes.2
  apply score_positive C l h a b sums w.support w.cash (w.debt+w.pay*w.c*e+w.p*M) w.y
    (w.early+w.pay*w.c*s) (w.late+sums.hit) (w.pay*(S-s)) sums.marks
    _ _ _ _ _ hl hh lh main hc.1 hb.2 dc.2.1 db.2.2
  have addN (i j : ℕ) : Nat.add i j = i+j := rfl
  have mulN (i j : ℕ) : Nat.mul i j = i*j := rfl
  have subN (i j : ℕ) : Nat.sub i j = i-j := rfl
  have divN (i j : ℕ) : Nat.div i j = i/j := rfl
  have powN (i j : ℕ) : Nat.pow i j = i^j := rfl
  simp only [check,addN,mulN,subN,divN,powN] at ok
  exact ok
def Row.Passes (w : Row) (tab : ℕ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    ∃ l h : ℕ, l < h ∧ h ≤ M ∧ coord l ≤ x ∧ x ≤ coord h ∧ 0 < w.law tab l h x

theorem passes {tab word n : ℕ} {w : Row} (ok : valid tab w word n = true)
    (sizes : w.lengths = true) : w.Passes tab := by
  intro x lo hi
  have pm := pos
  obtain ⟨l,h,lh,hm,left,right,good⟩ := cover ok (x*M) (mul_nonneg lo pm.le)
    (by simpa using mul_le_mul_of_nonneg_right hi pm.le)
  have low : coord l ≤ x := (div_le_iff₀ pm).mpr left
  have high : x ≤ coord h := (le_div_iff₀ pm).mpr right
  have up : coord h ≤ 1 := (div_le_one pm).mpr (by exact_mod_cast hm)
  have ord : coord l < coord h := div_lt_div_of_pos_right (by exact_mod_cast lh) pm
  have gap := sub_pos.mpr ord
  let C : Cell := ⟨coord l,coord h,(x-coord l)/(coord h-coord l),
    div_nonneg (Nat.cast_nonneg _) pm.le,ord.le,up,div_nonneg (sub_nonneg.mpr low) gap.le,
    (div_le_one gap).mpr (sub_le_sub high le_rfl)⟩
  have eq : C.y = x := by
    change (1-(x-coord l)/(coord h-coord l))*coord l+
      (x-coord l)/(coord h-coord l)*coord h = x
    linarith only [div_mul_cancel₀ (x-coord l) gap.ne']
  refine ⟨l,h,lh,hm,low,high,?_⟩
  have result := checked C tab l h w rfl rfl lh.le hm sizes good
  rwa [eq] at result


end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.passes

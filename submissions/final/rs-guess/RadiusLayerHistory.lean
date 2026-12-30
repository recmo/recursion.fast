import RadiusLayer
import RadiusChordTables

namespace RadiusHistory.Peak
open Finset RadiusChord RadiusChordTables
open scoped Classical
noncomputable section
variable {α ι : Type} [Fintype α] [Fintype ι]
variable {s : α → Finset ι} {m A B k : ℕ}

theorem global (P : Peak s m A B Set.univ) : P.main.Global :=
  fun _ hn hm => P.comparison ⟨Set.mem_univ _,hn,hm⟩

theorem clip0 (P : Peak s 67200 10 1 Set.univ) :
    HistoryChoices params0 rows0 P.main :=
  history0 P.main P.global rfl rfl

theorem clip1 (P : Peak s 5880 500 71 Set.univ) :
    HistoryChoices params1 rows1 P.main :=
  history1 P.main P.global rfl rfl

theorem mean (P : Peak s m A B Set.univ) (hk : 0 < k)
    (pairs : ∀ u v, v ≠ u → (s u ∩ s v).card < k)
    (atom : ∀ u, P.w u ≤ 1/(m:ℝ)) :
    avg P.main.p P.y ≤ (k:ℝ)/m := by
  have hm := Nat.cast_pos (α := ℝ) |>.mpr P.hm
  have bound (u : α) : ∑ i ∈ s u, P.y i ≤ (k:ℝ) := by
    have ov := P.overlap u (r := (k:ℝ)-1) (fun v h => by
      have e : ((s u ∩ s v).card:ℝ)+1 ≤ k := by exact_mod_cast pairs u v h
      linarith)
    have tiny := (le_div_iff₀ hm).mp (atom u)
    have kr : 0 ≤ (k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hk)
    linarith [mul_nonneg kr (P.w0 u)]
  rw [← P.main.site_mean P.y]
  calc
    _ ≤ ∑ u, P.main.w u * ((k:ℝ)/m) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (bound u) hm.le) (P.main.pos u).le
    _ = _ := by rw [← sum_mul,P.main.mass,one_mul]

theorem inverse (P : Peak s m A B Set.univ) {p : ℝ} (hp : 0 ≤ p)
    (total : (Fintype.card ι:ℝ)*p = m) :
    avg P.main.p (fun i => p / P.y i) ≤ 1 := by
  have hm := Nat.cast_pos (α := ℝ) |>.mpr P.hm
  change (∑ i, P.main.y i / (m:ℝ) * (p/P.y i)) ≤ 1
  rw [P.main_y]
  calc
    _ ≤ ∑ _i : ι, p / (m:ℝ) := by
      apply sum_le_sum
      intro i _
      by_cases h : P.y i = 0
      · simp only [h,zero_div,zero_mul]
        exact div_nonneg hp hm.le
      exact le_of_eq (by field_simp)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,← mul_div_assoc,total,div_self hm.ne']

end
end RadiusHistory.Peak
#print axioms RadiusHistory.Peak.clip0
#print axioms RadiusHistory.Peak.clip1
#print axioms RadiusHistory.Peak.mean
#print axioms RadiusHistory.Peak.inverse

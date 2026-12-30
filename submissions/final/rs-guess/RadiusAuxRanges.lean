import RadiusAuxOrigin

namespace RadiusHistory.AuxDebit
noncomputable section
variable {α κ : Type} [Fintype α] [Fintype κ] (L : Law α κ) (j : κ)

theorem tail_all (t : ℕ) : L.tail t 2 j = hit (t-1) (L.y j) := by
  cases t with
  | zero => simp [Law.tail,Law.future,Law.threshold,hit,power]
  | succ n => exact (hit_eq L j n).symm

theorem range_from_endpoints {V l u : ℝ} (g : Blocks V)
    {c b t : ℕ} (ct : c ≤ t)
    (lo : 0 ≤ l) (low : l ≤ L.y j) (high : L.y j ≤ u) (hi : u ≤ 1)
    (left : g.early.u ≤ max 0 (hit (c-1) l - hit (c-2) u))
    (right : hit (c-1) u ≤ g.early.v)
    (late : b < t → g.late.u ≤ 0 ∧ hit (t-2) u - hit (b-1) l ≤ g.late.v) :
    g.Covers (fun i => L.tail i 2 j) c b t := by
  have y0 := lo.trans low
  have y1 := high.trans hi
  have small (i : ℕ) := hit_increasing i lo low y1
  have large (i : ℕ) := hit_increasing i y0 high hi
  apply g.covers_of_extrema _ _ _ _ (mono L j)
  · intro i
    rw [tail_all]
    exact origin_nonneg _ y0 y1
  · rw [min_eq_right ct,tail_all,tail_all,Nat.sub_sub]
    exact left.trans (max_le_max le_rfl (sub_le_sub (small _) (large _)))
  · rw [tail_all]
    exact (large _).trans right
  · intro lt
    rw [tail_all,tail_all,Nat.sub_sub]
    exact ⟨(late lt).1,(sub_le_sub (large _) (small _)).trans (late lt).2⟩

end
end RadiusHistory.AuxDebit
#print axioms RadiusHistory.AuxDebit.range_from_endpoints

import RadiusL2Adjust

namespace RadiusL2.Numeric.Sheet
noncomputable section

variable {s : Sheet} {p : Bool} {limit : ℤ}

def Covers (s : Sheet) (p : Bool) (limit : ℤ) (l h : ℕ) :=
  l ≤ h ∧ ∀ z, point l ≤ z → z ≤ point h →
    ∃ x y, l ≤ x ∧ x < y ∧ y ≤ h ∧ point x ≤ z ∧ z ≤ point y ∧ limit ≤ s.bound p x y

theorem check_cells {ys : List ℕ} {l : ℕ} (ok : s.check p limit l ys = true) :
    l ≤ stops l ys ∧ (ys ≠ [] → s.Covers p limit l (stops l ys)) := by
  induction ys generalizing l with
  | nil => simp [stops]
  | cons y ys ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨lt,b⟩,rest⟩ := ok
    have ⟨le,k⟩ := ih rest
    have lh := lt.le.trans le
    refine ⟨lh,fun _ => ⟨lh,?_⟩⟩
    intro z lz zh
    rcases le_or_gt z (point y) with hy|hy
    · exact ⟨l,y,le_rfl,lt,le,lz,hy,b⟩
    have ne : ys ≠ [] := by
      intro r
      subst ys
      exact hy.not_ge zh
    obtain ⟨a,c,ya,sub⟩ := (k ne).2 z hy.le zh
    exact ⟨a,c,lt.le.trans ya,sub⟩

theorem Covered.cells {l h : ℕ} (ok : s.Covered p limit l h) :
    l ≤ h ∧ (l < h → s.Covers p limit l h) := by
  induction ok with
  | @part x y ys r =>
    obtain ⟨v,rfl⟩ := r
    obtain ⟨le,c⟩ := check_cells v
    exact ⟨le,fun lt => c (by intro e; subst ys; exact (lt_irrefl x) lt)⟩
  | @join x y z _ _ a b =>
    refine ⟨a.1.trans b.1,fun lt => ?_⟩
    rcases a.1.eq_or_lt with rfl|e
    · exact b.2 lt
    rcases b.1.eq_or_lt with rfl|f
    · exact a.2 lt
    refine ⟨lt.le,?_⟩
    intro v xv vz
    rcases le_total v (point y) with h|h
    · obtain ⟨l,u,xl,lu,uy,rest⟩ := (a.2 e).2 v xv h
      exact ⟨l,u,xl,lu,uy.trans f.le,rest⟩
    obtain ⟨l,u,yl,rest⟩ := (b.2 f).2 v h vz
    exact ⟨l,u,e.le.trans yl,rest⟩

end
end RadiusL2.Numeric.Sheet

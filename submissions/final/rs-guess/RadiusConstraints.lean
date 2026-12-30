import RadiusBandSelect

namespace RadiusHistory.Band
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι]
variable {s : α → Finset ι} {m A B : ℕ}

def below (x : ι → ℝ) (b : ℝ) (i : ι) := x i - b
def above (x : ι → ℝ) (b : ℝ) (i : ι) := b - x i

theorem upper_mean {w x : ι → ℝ} (mass : ∑ i, w i = 1) {b : ℝ} (h : avg w x ≤ b) :
    avg w (below x b) ≤ 0 := by
  unfold avg below
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass,one_mul]
  exact sub_nonpos.mpr h

theorem lower_mean {w x : ι → ℝ} (mass : ∑ i, w i = 1) {b : ℝ} (h : b ≤ avg w x) :
    avg w (above x b) ≤ 0 := by
  unfold avg above
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass,one_mul]
  exact sub_nonpos.mpr h

variable (P : Peak s m A B Set.univ)

def cutFn (d : ℕ) (c : Cut) : ι → ℝ :=
  let x := if c.index = 0 then tilt (d/1000) P.y else P.main.polynomial.law.tail c.index 2
  let b := c.threshold / (10^7:ℝ)
  if c.low then below x b else above x b

theorem cut_mean {d : ℕ} (c : Cut) (h : c.fits (tests P d)) :
    avg P.main.p (cutFn P d c) ≤ 0 := by
  unfold cutFn
  unfold Cut.fits tests at h
  split at h
  · rename_i e
    simp only [e,ite_true]
    exact upper_mean P.main.pmass h
  · rename_i e
    simp only [e]
    exact lower_mean P.main.pmass h

def constraints (k d : ℕ) (p l h : ℝ) (cuts : List Cut) : List (ι → ℝ) :=
  let x := fun i => clamped (k/(m:ℝ)) (1/10^10) (P.y i)
  [below (fun i => p/P.y i) 1,below P.y (k/(m:ℝ)),below x h,above x l] ++
    cuts.map (cutFn P d)

theorem constraints_mean {k d : ℕ} {p l h : ℝ} {cuts : List Cut}
    (hk : 0 < k) (pairs : ∀ u v, v ≠ u → (s u ∩ s v).card < k)
    (atom : ∀ u, P.w u ≤ 1/(m:ℝ))
    (hp : 0 ≤ p) (sites : (Fintype.card ι:ℝ)*p = m)
    (left : l ≤ expected P k) (right : expected P k ≤ h)
    (ok : ∀ c ∈ cuts, c.fits (tests P d)) :
    ∀ x ∈ constraints P k d p l h cuts, avg P.main.p x ≤ 0 := by
  intro x hx
  simp only [constraints,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hx
  rcases hx with (rfl|rfl|rfl|rfl)|⟨c,hc,rfl⟩
  · exact upper_mean P.main.pmass (P.inverse hp sites)
  · exact upper_mean P.main.pmass (P.mean hk pairs atom)
  · exact upper_mean P.main.pmass right
  · exact lower_mean P.main.pmass left
  · exact cut_mean P c (ok c hc)

def combine : List (ℕ × (ι → ℝ)) → ι → ℝ
  | [], _ => 0
  | (n,x)::xs, i => n*x i + combine xs i

theorem combine_nonpos {w : ι → ℝ} (xs : List (ℕ × (ι → ℝ)))
    (ok : ∀ t ∈ xs, avg w t.2 ≤ 0) : avg w (combine xs) ≤ 0 := by
  induction xs with
  | nil => simp [avg,combine]
  | cons t xs ih =>
    obtain ⟨n,x⟩ := t
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have e : avg w (combine ((n,x)::xs)) = n*avg w x + avg w (combine xs) := by
      simp only [avg,combine,mul_add,sum_add_distrib,mul_sum]
      exact congrArg (· + _) (sum_congr rfl fun i _ => mul_left_comm _ _ _)
    rw [e]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) head) (ih tail)

theorem refute {xs : List (ℕ × (ι → ℝ))}
    (ok : ∀ t ∈ xs, avg P.main.p t.2 ≤ 0)
    (pos : ∀ i, 0 < P.y i → combine xs i > 0) : False := by
  have someSite : ∃ i, 0 < P.main.p i := by
    by_contra! h
    have e := sum_nonpos (s := univ) (fun i _ => h i)
    rw [P.main.pmass] at e
    norm_num at e
  have good (i : ι) (h : 0 < P.main.p i) : 0 < P.main.p i * combine xs i := by
    apply mul_pos h
    apply pos
    apply (P.y0 i).lt_of_ne
    intro e
    change 0 < P.main.y i/(m:ℝ) at h
    rw [P.main_y,← e,zero_div] at h
    exact h.false
  obtain ⟨i,hi⟩ := someSite
  apply (combine_nonpos xs ok).not_gt
  apply sum_pos' _ ⟨i,mem_univ i,good i hi⟩
  intro j _
  rcases (P.main.ppos j).eq_or_lt with h|h
  · rw [← h,zero_mul]
  exact (good j h).le

end
end RadiusHistory.Band
#print axioms RadiusHistory.Band.constraints_mean
#print axioms RadiusHistory.Band.refute

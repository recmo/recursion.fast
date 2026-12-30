import RadiusAuxOrigin

namespace RadiusHistory.AuxDebit.Cell
open Finset
noncomputable section

variable {κ ι : Type} [Fintype κ] {w x : κ → ℝ} (v : Dual) (ρ a : ℝ) (c b : ℕ)

theorem dual_mean (mass : ∑ j, w j = 1) (hy : 0 ≤ v.y)
    (support : avg w (fun j => ρ/x j) ≤ 1) (frequency : avg w x ≤ a)
    (early : avg w (fun j => hit (c-1) (x j)) ≤ a)
    (late : a ≤ avg w (fun j => hit (b-1) (x j)) ∨ v.l = 0) :
    avg w (fun j => atSite v ρ a c b (x j)) ≤ 0 := by
  have add (f g : κ → ℝ) : avg w (fun j => f j + g j) = avg w f + avg w g := by
    simp only [avg,mul_add,sum_add_distrib]
  have const (z : ℝ) : avg w (fun _ => z) = z := by
    rw [avg,← sum_mul,mass,one_mul]
  simp only [atSite,add,Law.avg_mul,Law.avg_sub,const]
  apply add_nonpos (add_nonpos (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos v.p0 (sub_nonpos.mpr support))
    (mul_nonpos_of_nonneg_of_nonpos hy (sub_nonpos.mpr frequency)))
    (mul_nonpos_of_nonneg_of_nonpos v.h0 (sub_nonpos.mpr early)))
  rcases late with h|h
  · exact mul_nonpos_of_nonneg_of_nonpos v.l0 (sub_nonpos.mpr h)
  · simp [h]

/-- Every checked crossing with a nonpositive dual forces a positive
trial mean. Zero-mass sites require no interval witness. -/
theorem exists_trial (I : Finset ι) (pay : ι → κ → ℝ)
    (mass : ∑ j, w j = 1) (nn : ∀ j, 0 ≤ w j)
    (dual : avg w (fun j => atSite v ρ a c b (x j)) ≤ 0)
    (localBound : ∀ j, 0 < w j →
      0 < atSite v ρ a c b (x j) + ∑ i ∈ I, pay i j) :
    ∃ i ∈ I, 0 < avg w (pay i) := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < w j := by
    by_contra! h
    have := sum_nonpos (s := univ) (fun j _ => h j)
    linarith
  have strict : 0 < ∑ j, w j * (atSite v ρ a c b (x j) + ∑ i ∈ I, pay i j) := by
    apply sum_pos' _ ⟨j,mem_univ _,mul_pos hj (localBound j hj)⟩
    intro k _
    rcases (nn k).eq_or_lt with h|h
    · rw [← h,zero_mul]
    · exact (mul_pos h (localBound k h)).le
  simp only [mul_add,mul_sum,sum_add_distrib] at strict
  rw [sum_comm (s := univ) (t := I)] at strict
  by_contra! h
  exact strict.not_ge (add_nonpos dual (sum_nonpos h))

variable {α : Type} [Fintype α] (L : Law α κ) (I : Finset ι) (q : ι → Trial)
    (δ d : ℝ) {V : ℝ} (g : ι → κ → Blocks V)

def pay (i : ι) (j : κ) :=
  let h := fun n => L.tail n 2 j
  let t := (q i).t
  (q i).fee + (q i).R*(h t/L.y j) + (q i).V*tailSum h t +
    (q i).J*(markBound h a c b t + (g i j).gain h c b t - δ)

def priced (j : κ) (i : ι) := {q i with r := (g i j).late.s}

theorem expand_site (j : κ) (hj : 0 < L.y j) (e s : ℝ)
    (hc : 0 < c) (bracket : c < b ∨ I = ∅)
    (ok : ∀ i ∈ I, (priced q g j i).Valid c b)
    (ec : ∀ i ∈ I, (g i j).early.c = e) (es : ∀ i ∈ I, (g i j).early.s = s)
    (lc : ∀ i ∈ I, (g i j).late.c = d) (zero : ∀ i ∈ I, (g i j).zero = d) :
    (∑ i ∈ I, pay a c b L q δ g i j) =
      actualScore I (priced q g j) a δ e s d c b (L.y j) := by
  rcases bracket with lt|rfl
  · have H (n : ℕ) (hn : 0 < n) : hit (n-1) (L.y j) = L.tail n 2 j := by
      rw [hit_eq,Nat.sub_add_cancel hn]
    have M (n : ℕ) (hn : 0 < n) :
        marks (n-1) (L.y j) = tailSum (fun i => L.tail i 2 j) n := by
      rw [marks_eq,Nat.sub_add_cancel hn]
    refine (collected I (priced q g j) a δ e s d c b (fun i => g i j)
      (fun i => L.tail i 2 j) (fun i => L.tail i 2 j/L.y j)
      lt ok ec es lc (fun _ _ => rfl) zero).trans ?_
    have hb := hc.trans lt
    unfold actualScore
    rw [H _ hc,H _ hb,M _ hc,M _ hb]
    unfold columns
    dsimp only
    refine congrArg₂ (· + ·) rfl ?_
    apply sum_congr rfl
    intro i hi
    have ht : 0 < (priced q g j i).t := by
      rcases (ok i hi).1 with eq|ge
      · exact eq.symm ▸ hc
      · exact hb.trans_le ge
    rw [pair_eq _ _ hj,H _ ht,M _ ht]
  · simp [actualScore,columns]

/-- The selected site interval may vary freely. Its existence suffices. -/
theorem crossing (pos : 0 ≤ ρ) (hy : 0 ≤ v.y) (hc : 0 < c)
    (bracket : c < b ∨ I = ∅)
    (mass : ∑ j, w j = 1) (nn : ∀ j, 0 ≤ w j)
    (support : avg w (fun j => ρ/L.y j) ≤ 1) (frequency : avg w L.y ≤ a)
    (early : avg w (L.tail c 2) ≤ a)
    (late : a ≤ avg w (L.tail b 2) ∨ v.l = 0)
    (active : ∀ j, 0 < w j → 0 < L.y j)
    (cover : ∀ j, 0 < w j → ∃ e s l u : ℝ, ∃ lu : l ≤ u, ∃ hu : u ≤ 1,
      l ≤ L.y j ∧ L.y j ≤ u ∧
      Checked v ρ a c b I (priced q g j) δ d e s l u lu hu ∧
      ∀ i ∈ I, (priced q g j i).Valid c b ∧ (g i j).early.c = e ∧
        (g i j).early.s = s ∧ (g i j).late.c = d ∧ (g i j).zero = d) :
    ∃ i ∈ I, 0 < avg w (pay a c b L q δ g i) := by
  have H (n : ℕ) (hn : 0 < n) :
      (fun j => hit (n-1) (L.y j)) = L.tail n 2 := by
    funext j
    rw [hit_eq,Nat.sub_add_cancel hn]
  have upper := early
  rw [← H c hc] at upper
  have lower : a ≤ avg w (fun j => hit (b-1) (L.y j)) ∨ v.l = 0 := by
    rcases late with h|h
    · by_cases hb : 0 < b
      · rw [H _ hb]
        exact .inl h
      · have hb0 : b = 0 := by omega
        subst b
        left
        simpa [hit,power,Law.tail,Law.future,Law.threshold,avg] using h
    · exact .inr h
  apply exists_trial v ρ a c b I _ mass nn
    (dual_mean v ρ a c b mass hy support frequency upper lower)
  intro j hj
  obtain ⟨e,s,l,u,lu,hu,low,high,checked,ok⟩ := cover j hj
  have valid := fun i hi => (ok i hi).1
  rw [expand_site a c b L I q δ d g j (active j hj) e s hc bracket valid
    (fun i hi => (ok i hi).2.1) (fun i hi => (ok i hi).2.2.1)
    (fun i hi => (ok i hi).2.2.2.1) (fun i hi => (ok i hi).2.2.2.2)]
  exact checked_positive v ρ a c b I _ δ d pos hy bracket valid checked (active j hj) low high

/-- Transfer the selected trial to the clipped rewards. Only the
slope of its late debit line varies between sites. -/
theorem transfer (P : Maximum α κ) (i : ι) (lt : c < b)
    (side : (q i).t = c ∨ b ≤ (q i).t) (nn : 0 ≤ (q i).J)
    (hc : avg P.p (P.polynomial.law.tail c 2) ≤ a)
    (hb : a ≤ avg P.p (P.polynomial.law.tail b 2))
    (hδ : 0 ≤ δ) (cost : P.polynomial.law.eta ≤ δ^2)
    (lines : ι → κ → Blocks (P.polynomial.law.eta/4))
    (cover : ∀ j, (lines i j).Covers (fun n => P.polynomial.law.tail n 2 j) c b (q i).t)
    (positive : 0 < avg P.p (pay a c b P.polynomial.law q δ lines i)) :
    let L := P.polynomial.law
    let t := (q i).t
    0 < (q i).fee + (q i).R * avg P.p (fun j => L.tail t 2 j / L.y j) +
      (q i).V * avg P.p (fun j => tailSum (fun n => L.tail n 2 j) t) +
      (q i).J * ∑ n ∈ range t, reward P a n := by
  have add (f k : κ → ℝ) : avg P.p (fun j => f j + k j) = avg P.p f + avg P.p k := by
    simp only [avg,mul_add,sum_add_distrib]
  have const (z : ℝ) : avg P.p (fun _ => z) = z := by
    rw [avg,← sum_mul,P.pmass,one_mul]
  change 0 < avg P.p (fun j => pay a c b P.polynomial.law q δ lines i j) at positive
  simp only [pay,add,Law.avg_mul,Law.avg_sub,const] at positive
  have h := two_blocks P a δ c b (q i).t lt (by omega) hc hb hδ cost (lines i) cover
  simp only [add] at h
  exact positive.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left h nn))

end
end RadiusHistory.AuxDebit.Cell
#print axioms RadiusHistory.AuxDebit.Cell.crossing
#print axioms RadiusHistory.AuxDebit.Cell.transfer

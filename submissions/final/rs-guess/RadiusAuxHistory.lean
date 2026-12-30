import RadiusAuxDebit

namespace RadiusHistory.AuxDebit
open Finset RadiusChord
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι]

theorem frequency_bounds (L : Law α ι) (j : ι) : 0 ≤ L.y j ∧ L.y j ≤ 1 := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (L.pos i).le
      (by rcases L.binary i j with h|h <;> simp [h])
  · rw [← L.mass]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (L.pos i).le
      (by rcases L.binary i j with h|h <;> simp [h])

theorem bounds (L : Law α ι) (j : ι) (n k : ℕ) :
    0 ≤ L.tail n k j ∧ L.tail n k j ≤ 1 := by
  obtain ⟨hl,hu⟩ := frequency_bounds L j
  induction n generalizing k with
  | zero =>
    simp only [Law.tail,Law.future,Law.threshold]
    split <;> simp
  | succ n ih =>
    rw [Law.tail_step]
    have hn := sub_nonneg.mpr hu
    exact ⟨add_nonneg (mul_nonneg hl (ih (k-1)).1) (mul_nonneg hn (ih k).1),
      by linarith only [mul_le_of_le_one_right hl (ih (k-1)).2,
        mul_le_of_le_one_right hn (ih k).2]⟩

theorem site (L : Law α ι) (j : ι) (t : ℕ) :
    ∑ i ∈ range t, L.price j * spread (L.tail i 2 j) ≤ 2 := by
  obtain ⟨hl,hu⟩ := frequency_bounds L j
  rcases hu.eq_or_lt with h|h
  · simp [Law.price,h]
  let R := fun i => 2 - L.tail i 1 j - L.tail i 2 j
  have step (i : ℕ) : R i - R (i+1) = L.y j * (1-L.tail i 2 j) := by
    unfold R
    rw [L.tail_step i 1,L.tail_step i 2,show 1-1=(0:ℕ) by decide,
      show 2-1=(1:ℕ) by decide,L.tail_zero]
    ring
  have all (n : ℕ) : (1-L.y j) * (∑ i ∈ range (n+2), L.price j * spread (L.tail i 2 j))
      ≤ 2*(1-L.y j) - R (n+2) := by
    induction n with
    | zero =>
      norm_num [R,sum_range_succ,Law.tail_one,Law.tail_two,spread]
      linarith
    | succ n ih =>
      rw [show n.succ+2=n+2+1 by omega,sum_range_succ,mul_add]
      have eq : (1-L.y j)*(L.price j * spread (L.tail (n+2) 2 j)) =
          L.y j * spread (L.tail (n+2) 2 j) := by
        unfold Law.price
        field_simp [sub_pos.mpr h]
      rw [eq]
      unfold spread at ih ⊢
      nlinarith only [ih,step (n+2),mul_nonneg hl (sq_nonneg (1-L.tail (n+2) 2 j))]
  match t with
  | 0 => simp
  | 1 => simp [Law.tail_two,spread]
  | n+2 =>
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    have nn : 0 ≤ R (n+2) := by
      unfold R
      linarith [(bounds L j (n+2) 1).2,(bounds L j (n+2) 2).2]
    linarith only [all n,nn]

theorem total (P : Maximum α ι) (t : ℕ) :
    let L := P.polynomial.law
    ∑ i ∈ range t, L.reserve (L.tail i 2) ≤ 2 := by
  let L := P.polynomial.law
  change ∑ i ∈ range t, avg P.p (fun j => L.price j * spread (L.tail i 2 j)) ≤ 2
  simp only [avg]
  rw [sum_comm]
  simp_rw [← mul_sum _ _ (P.p _)]
  exact (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (site L j t) (P.ppos j))).trans
    (by rw [← sum_mul,P.pmass,one_mul])

theorem reserve_pos (P : Maximum α ι) (i : ℕ) :
    let L := P.polynomial.law
    0 ≤ L.reserve (L.tail i 2) := by
  let L := P.polynomial.law
  apply sum_nonneg
  intro j _
  obtain ⟨hl,hu⟩ := frequency_bounds L j
  obtain ⟨lo,hi⟩ := bounds L j i 2
  exact mul_nonneg (P.ppos j) (mul_nonneg (div_nonneg hl (sub_nonneg.mpr hu))
    (mul_nonneg lo (sub_nonneg.mpr hi)))

def quad (a V b : ℝ) : Quadratic :=
  ⟨a/2-(b^2+a^2+V)/(4*b), 1/2+2*a/(4*b), 1/(4*b)⟩

theorem formula (a V b x : ℝ) (hb : 0 < b) :
    (quad a V b).eval x = (x+a)/2 - (b^2+(x-a)^2+V)/(4*b) := by
  unfold Quadratic.eval quad Q
  dsimp only
  field_simp
  ring

theorem conditional (P : Maximum α ι) (a b : ℝ) (hb : 0 < b)
    (f : ι → ℝ) (bit : ∀ j, f j = 0 ∨ f j = 1) :
    (quad a (P.polynomial.law.eta/4) b).eval (avg P.p f) ≤
      avg P.w (fun u => min (P.fraction f u) a) := by
  let η := P.polynomial.law.eta
  have he : 0 ≤ η := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [← P.site_mean,formula _ _ _ _ hb]
  apply variance_clip P.mass (fun u => (P.pos u).le) _ (P.binary_var bit)
  all_goals
    let x := avg P.w (P.fraction f)
    have diff : gap a x ((x+a)/2-(b^2+(x-a)^2+η/4)/(4*b)) =
        (b^2+(x-a)^2+η/4)/(2*b) := by unfold gap; field_simp; ring
    rw [diff]
  · positivity
  · rw [div_pow,le_div_iff₀ (by positivity)]
    change ((x-a)^2+η*x*(1-x))*(2*b)^2 ≤ _
    nlinarith only [sq_nonneg (b^2-((x-a)^2+η/4)),
      mul_nonneg (mul_nonneg he (sq_nonneg b)) (sq_nonneg (2*x-1))]

end
end RadiusHistory.AuxDebit

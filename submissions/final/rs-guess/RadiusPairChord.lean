import RadiusAuxBracket

namespace RadiusHistory.AuxDebit.Crossing
open Finset
noncomputable section

def pairs (i : ℕ) : ℝ := i*((i:ℝ)-1)

theorem step (i : ℕ) : pairs (i+1) - pairs i = 2*i := by
  unfold pairs
  push_cast
  ring

variable {μ q : ℕ → ℝ}

/-- The slope at r separates the two ranges. -/
theorem slopes (inc : ∀ i ≥ 1, μ (i+1) - μ i = 2*i*q i) (dec : Antitone q)
    (c r b : ℕ) (pc : 1 ≤ c) (cr : c ≤ r) (rb : r ≤ b) :
    (pairs r-pairs c)*q r ≤ μ r-μ c ∧ μ b-μ r ≤ (pairs b-pairs r)*q r := by
  have lower (i : ℕ) (lo : c ≤ i) (hi : i ≤ r) :
      (pairs i-pairs c)*q r ≤ μ i-μ c := by
    induction i,lo using Nat.le_induction with
    | base => simp
    | succ i ge ih =>
      have h := mul_le_mul_of_nonneg_left (dec (show i ≤ r by omega))
        (show 0 ≤ (2:ℝ)*i by positivity)
      linarith only [ih (by omega),inc i (pc.trans ge),h,congrArg (· * q r) (step i)]
  refine ⟨lower r cr le_rfl,?_⟩
  induction b,rb using Nat.le_induction with
  | base => simp
  | succ i ge ih =>
    have h := mul_le_mul_of_nonneg_left (dec ge) (show 0 ≤ (2:ℝ)*i by positivity)
    linarith only [ih,inc i (by omega),h,congrArg (· * q r) (step i)]

theorem ordered {i j : ℕ} (p : 1 ≤ i) (ij : i ≤ j) : pairs i ≤ pairs j := by
  unfold pairs
  have le : (i:ℝ) ≤ j := by exact_mod_cast ij
  exact mul_le_mul le (sub_le_sub_right le 1)
    (sub_nonneg.mpr (by exact_mod_cast p)) (Nat.cast_nonneg _)

theorem lower (inc : ∀ i ≥ 1, μ (i+1) - μ i = 2*i*q i) (dec : Antitone q)
    (c r b : ℕ) (pc : 1 ≤ c) (cr : c ≤ r) (rb : r ≤ b)
    {a : ℝ} (hc : μ c ≤ a) (hb : a ≤ μ b) :
    (pairs b-pairs r)*μ c + (pairs r-pairs c)*a ≤ (pairs b-pairs c)*min (μ r) a := by
  have x := sub_nonneg.mpr (ordered pc cr)
  have y := sub_nonneg.mpr (ordered (pc.trans cr) rb)
  obtain ⟨l,h⟩ := slopes inc dec c r b pc cr rb
  rcases le_total (μ r) a with e|e
  · rw [min_eq_left e]
    linarith only [mul_le_mul_of_nonneg_left l y, mul_le_mul_of_nonneg_left h x,
      mul_le_mul_of_nonneg_left hb x]
  · rw [min_eq_right e]
    linarith only [mul_le_mul_of_nonneg_left hc y]

def weight (b c r : ℕ) : ℝ :=
  ((r:ℝ)-c)*pairs b - (pairs r*(r-2:ℝ)-pairs c*(c-2:ℝ))/3

theorem advance (b c r : ℕ) :
    weight b c (r+1) = weight b c r + (pairs b-pairs r) := by
  unfold weight pairs
  push_cast
  ring

theorem sum_lower (inc : ∀ i ≥ 1, μ (i+1) - μ i = 2*i*q i) (dec : Antitone q)
    (mon : Monotone μ) (c b t : ℕ) (pc : 1 ≤ c) (cb : c < b) (bt : b ≤ t)
    {a K : ℝ} (hc : μ c ≤ a) (hb : a ≤ μ b)
    (rounded : weight b c b ≤ K*(pairs b-pairs c)) :
    tailSum μ c + ((t:ℝ)-c)*a + K*(μ c-a) ≤ ∑ i ∈ range t, min (μ i) a := by
  let z := pairs b-pairs c
  have pos : 0 < z := by
    have := ordered (show 1 ≤ c+1 by omega) cb
    unfold z
    linarith only [this,step c,show (1:ℝ) ≤ c by exact_mod_cast pc]
  have pre (r : ℕ) (lo : c ≤ r) (hi : r ≤ b) :
      z*(tailSum μ c + ((r:ℝ)-c)*a) + weight b c r*(μ c-a) ≤
      z*(∑ i ∈ range r, min (μ i) a) := by
    induction r,lo using Nat.le_induction with
    | base =>
      have e : (∑ i ∈ range c, min (μ i) a) = tailSum μ c :=
        sum_congr rfl fun i h => min_eq_left ((mon (mem_range.mp h).le).trans hc)
      simp [e,weight]
    | succ i ge ih =>
      rw [sum_range_succ,advance,Nat.cast_succ]
      specialize ih (by omega)
      unfold z at *
      linarith only [ih,lower inc dec c i b pc ge (by omega) hc hb]
  induction t,bt using Nat.le_induction with
  | base =>
    apply le_of_mul_le_mul_left _ pos
    linarith only [pre b cb.le le_rfl,
      mul_le_mul_of_nonpos_right (show weight b c b ≤ K*z from rounded) (sub_nonpos.mpr hc)]
  | succ i ge ih =>
    rw [sum_range_succ,min_eq_right (hb.trans (mon ge)),Nat.cast_succ]
    linarith only [ih]

theorem closed (b c : ℕ) : 3*weight b c b =
    ((b:ℝ)-c)*(3*((b:ℝ)-c)*(b+c-1)-((b:ℝ)-c-1)*(b+2*c-2)) := by
  unfold weight pairs
  ring

def ticks (S c b : ℕ) :=
  (b-c)*S - (b-c-1)*(b+2*c-2)*S/(3*(b+c-1))

theorem rounded (S c b : ℕ) (ps : 0 < S) (pc : 2 ≤ c) (cb : c < b) :
    weight b c b ≤ ((ticks S c b:ℝ)/S)*(pairs b-pairs c) := by
  let f := (b-c-1)*(b+2*c-2)*S
  let d := 3*(b+c-1)
  have hn : (b-c)*S*d ≤ ticks S c b*d + f := by
    have le : (b-c)*S ≤ ticks S c b + f/d := by unfold ticks; dsimp [d,f]; omega
    exact (Nat.mul_le_mul_right d le).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.div_mul_le_self f d) _)
  unfold f d at hn
  have hr : ((b:ℝ)-c)*S*(3*(b+c-1:ℝ)) ≤
      (ticks S c b:ℝ)*(3*(b+c-1:ℝ)) + ((b:ℝ)-c-1)*(b+2*c-2:ℝ)*S := by
    rw [← Nat.cast_sub cb.le,← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ b-c by omega),
      ← Nat.cast_add,← Nat.cast_sub (show 1 ≤ b+c by omega)]
    have eq : (b+2*c-2:ℝ) = ↑(b+2*c-2:ℕ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ b+2*c)]
      push_cast
      rfl
    rw [eq]
    exact_mod_cast hn
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast ps : (0:ℝ) < S)]
  have l := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (show (c:ℝ) ≤ b by exact_mod_cast cb.le))
  have e := congrArg (· * (S:ℝ)) (closed b c)
  unfold pairs
  linarith only [l,e]

variable {α ι : Type} [Fintype α] [Fintype ι] (L : Law α ι) (w : ι → ℝ)

def mean (i : ℕ) := avg w (L.tail i 2)
def slope (i : ℕ) := avg w fun j => L.y j ^ 2 / 2 * (1-L.y j)^(i-1)

theorem increment (i : ℕ) (hi : 1 ≤ i) :
    mean L w (i+1) - mean L w i = 2*i*slope L w i := by
  rw [mean,mean,← Law.avg_sub,slope,← Law.avg_mul]
  congr 1
  funext j
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  simp only [Law.tail_two,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
  ring

theorem decreasing (nn : ∀ j, 0 ≤ w j) : Antitone (slope L w) := by
  intro i r ir
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (nn j)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have f := frequency_bounds L j
  exact pow_le_pow_of_le_one (sub_nonneg.mpr f.2) (sub_le_self 1 f.1)
    (Nat.sub_le_sub_right ir 1)

theorem start (nn : ∀ j, 0 ≤ w j) {a : ℝ} (ha : avg w L.y ≤ a) : mean L w 2 ≤ a := by
  apply le_trans _ ha
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (nn j)
  have f := frequency_bounds L j
  rw [Law.tail_two]
  norm_num
  nlinarith only [mul_nonneg f.1 (sub_nonneg.mpr f.2)]

/-- For every late trial, including t = b, use the same coefficient. -/
theorem late (nn : ∀ j, 0 ≤ w j) (S c b t : ℕ) (ps : 0 < S)
    (pc : 2 ≤ c) (cb : c < b) (bt : b ≤ t)
    {a : ℝ} (hc : mean L w c ≤ a) (hb : a ≤ mean L w b) :
    tailSum (mean L w) c + ((t:ℝ)-c)*a +
      (ticks S c b:ℝ)/S*(mean L w c-a) ≤ ∑ i ∈ range t, min (mean L w i) a := by
  have mon : Monotone (mean L w) := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases h : i = 0
    · subst i
      simp [mean,avg,Law.tail_two]
    apply sub_nonneg.mp
    rw [increment L w i (by omega)]
    apply mul_nonneg (by positivity)
    apply sum_nonneg
    intro j _
    exact mul_nonneg (nn j) (mul_nonneg (by positivity)
      (pow_nonneg (sub_nonneg.mpr (frequency_bounds L j).2) _))
  exact sum_lower (increment L w) (decreasing L w nn) mon c b t (by omega) cb bt hc hb
    (rounded S c b ps pc cb)

end
end RadiusHistory.AuxDebit.Crossing
#print axioms RadiusHistory.AuxDebit.Crossing.sum_lower
#print axioms RadiusHistory.AuxDebit.Crossing.increment
#print axioms RadiusHistory.AuxDebit.Crossing.decreasing
#print axioms RadiusHistory.AuxDebit.Crossing.start
#print axioms RadiusHistory.AuxDebit.Crossing.late

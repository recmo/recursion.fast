import RadiusL2Sample
import RadiusGroupCurvature

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion RadiusCollect
noncomputable section

theorem next_step (n : ℕ) (x : ℝ) :
    nextHit (n+1) x = x*firstHit n x + (1-x)*nextHit n x := by
  unfold nextHit firstHit
  rw [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

theorem next_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    nextHit n x ≤ firstHit n x ∧ firstHit n x ≤ 1 := by
  have hn := sub_nonneg.mpr hx.2
  have xp := hx.1
  exact ⟨sub_le_self _ (by positivity),sub_le_self _ (by positivity)⟩

def tail : ℕ → ℕ → ℝ → ℝ
  | 0, r, _ => if r = 0 then 1 else 0
  | n+1, r, x => x*tail n (r-1) x + (1-x)*tail n r x

theorem tail_zero (n : ℕ) (x : ℝ) : tail n 0 x = 1 := by
  induction n with
  | zero => simp [tail]
  | succ n ih => simp [tail,ih]

theorem tail_one (n : ℕ) (x : ℝ) : tail n 1 x = firstHit n x := by
  induction n with
  | zero => simp [tail,firstHit]
  | succ n ih =>
    rw [tail,show 1-1 = (0:ℕ) by decide,tail_zero,ih]
    unfold firstHit
    rw [pow_succ]
    ring

theorem tail_two (n : ℕ) (x : ℝ) : tail n 2 x = nextHit n x := by
  induction n with
  | zero => simp [tail,nextHit,firstHit]
  | succ n ih =>
    rw [tail,show 2-1 = (1:ℕ) by decide,tail_one,ih,next_step]

theorem tail_mass (n r : ℕ) (x : ℝ) :
    tail n r x - tail n (r+1) x = n.choose r * x^r * (1-x)^(n-r) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [tail]
    | succ r => simp [tail]
  | succ n ih =>
    cases r with
    | zero =>
      rw [tail_zero,tail_one,firstHit]
      simp
    | succ r =>
      rw [tail,tail,Nat.succ_sub_one,Nat.succ_sub_one,Nat.succ_sub_succ_eq_sub]
      have h := ih r
      have g := ih (r+1)
      by_cases e : r+1 ≤ n
      · rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
        rw [show n-r = n-(r+1)+1 by omega,pow_succ (1-x)] at h ⊢
        rw [pow_succ x] at g
        linarith only [congrArg (x * ·) h,congrArg ((1-x)* ·) g]
      rw [Nat.choose_succ_succ,Nat.choose_eq_zero_of_lt (by omega : n < r+1)] at *
      simp only [Nat.cast_zero,zero_mul,add_zero,pow_succ] at g ⊢
      linarith only [congrArg (x * ·) h,congrArg ((1-x)* ·) g]

theorem tail_mono (n r : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    tail n r x ≤ tail n r y := by
  induction n generalizing r with
  | zero => simp [tail]
  | succ n ih =>
    have inc : 0 ≤ tail n (r-1) x - tail n r x := by
      cases r with
      | zero => simp
      | succ r =>
        rw [Nat.succ_sub_one,tail_mass]
        have := sub_nonneg.mpr (h.trans hy)
        positivity
    rw [tail,tail]
    linarith only [mul_nonneg (sub_nonneg.mpr h) inc,
      mul_le_mul_of_nonneg_left (ih (r-1)) (hx.trans h),
      mul_le_mul_of_nonneg_left (ih r) (sub_nonneg.mpr hy)]

theorem tail_eq {α ι : Type} [Fintype α] {w : α → ℝ} (s : α → Finset ι)
    (mass : ∑ i, w i = 1) (j : ι) (n r : ℕ) :
    chance s w n j r = tail n r (avg w (flag s j)) := by
  induction n generalizing r with
  | zero => simp [chance,iid,late,Deletion.count,tail]
  | succ n ih =>
    rw [next_chance s mass,tail,ih,ih]
    ring

theorem next_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    nextHit n x ≤ nextHit n y := by
  simpa only [tail_two] using tail_mono n 2 hx h hy

end
end RadiusL2
#print axioms RadiusL2.tail_mass

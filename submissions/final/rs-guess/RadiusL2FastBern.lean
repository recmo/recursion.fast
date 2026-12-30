import RadiusL2Pair
import RadiusGroupBinomial

namespace RadiusL2.Fast
open RadiusCollect Finset
noncomputable section

def Δ (f : ℕ → ℝ) (c : ℕ) := f (c+1) - f c

def mean (f : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, c, _ => f c
  | n+1, c, x => x*mean f n (c+1) x + (1-x)*mean f n c x

theorem step (f : ℕ → ℝ) (n c : ℕ) (x : ℝ) :
    mean (Δ f) n c x = mean f n (c+1) x - mean f n c x := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [mean,ih,ih,mean,mean]
    ring

theorem first (f : ℕ → ℝ) (n c : ℕ) (x : ℝ) :
    HasDerivAt (mean f n c) (n*mean (Δ f) (n-1) c x) x := by
  induction n generalizing c with
  | zero => simpa [mean] using hasDerivAt_const x (f c)
  | succ n ih =>
    have u := ((hasDerivAt_id' x).mul (ih (c+1))).add
      (((hasDerivAt_id' x).const_sub 1).mul (ih c))
    convert u using 1
    · funext y
      rw [mean]; rfl
    rw [Nat.succ_sub_one,Nat.cast_succ]
    have e : mean (Δ f) n c x = x * mean (Δ f) (n-1) (c+1) x + (1-x) * mean (Δ f) (n-1) c x ∨ n = 0 := by
      cases n with
      | zero => exact Or.inr rfl
      | succ n => exact Or.inl (by rw [mean,Nat.succ_sub_one])
    rcases e with e|rfl
    · linarith only [step f n c x,congrArg (fun y => (n:ℝ)*y) e]
    rw [step]; norm_num; ring

theorem twice (f : ℕ → ℝ) (n c : ℕ) :
    Twice (mean f n c) (fun x => n*mean (Δ f) (n-1) c x)
      (fun x => n*((n-1:ℕ)*mean (Δ (Δ f)) (n-2) c x)) :=
  ⟨first f n c,fun x => (first (Δ f) (n-1) c x).const_mul (n:ℝ)⟩

theorem bound {f : ℕ → ℝ} {a : ℝ} (h : ∀ c, f c ≤ if c = 0 then a else 0)
    (n c : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    mean f n c x ≤ (1-x)^n*(if c = 0 then a else 0) := by
  induction n generalizing c with
  | zero => simpa [mean] using h c
  | succ n ih =>
    have H := add_le_add (mul_le_mul_of_nonneg_left (ih (c+1)) hx.1)
      (mul_le_mul_of_nonneg_left (ih c) (sub_nonneg.mpr hx.2))
    simp only [Nat.succ_ne_zero,↓reduceIte,mul_zero,zero_add] at H
    rw [mean,pow_succ',mul_assoc]
    exact H

theorem mean_indicator (j n c : ℕ) (x : ℝ) :
    mean (fun k => if j ≤ k then 1 else 0) n c x = tail n (j-c) x := by
  induction n generalizing c with
  | zero => simp [mean,tail,Nat.sub_eq_zero_iff_le]
  | succ n ih =>
    rw [mean,ih,ih,tail,Nat.sub_sub]

theorem mean_pair (price : ℝ) (n c : ℕ) (x : ℝ) :
    mean (fun k => price*(if 2 ≤ k then 1 else 0) +
      (∑ i ∈ Ico 2 17, slope 2 (i+1)*(if i+1 ≤ k then 1 else 0))) n c x =
    price*tail n (2-c) x + ∑ i ∈ Ico 2 17, slope 2 (i+1)*tail n (i+1-c) x := by
  induction n generalizing c with
  | zero => simp [mean,tail,Nat.sub_eq_zero_iff_le]
  | succ n ih =>
    rw [mean,ih,ih]
    simp only [tail, Nat.sub_sub,mul_add,mul_sum,sum_add_distrib]
    simp only [mul_left_comm x (slope _ _),mul_left_comm (1-x) (slope _ _)]
    ring

end
end RadiusL2.Fast

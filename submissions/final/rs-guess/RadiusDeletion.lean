import RadiusHistory

namespace RadiusHistory.Deletion
open Finset
open scoped Classical
noncomputable section

structure Price where
  pair : ℝ
  late : ℝ
  firstClip : ℝ
  secondClip : ℝ

def Price.pay (p : Price) (k x y : ℝ) :=
  p.pair*(x-y) + p.late*y + p.firstClip*min k x + p.secondClip*min k y

structure Cap where
  H : ℝ
  G : ℝ
  first : ℝ
  second : ℝ
  high : H ≤ G
  g0 : 0 ≤ G
  f0 : 0 ≤ first
  s0 : 0 ≤ second

def Cap.rate (c : Cap) := c.G + c.first + c.second

def Cap.covers (c : Cap) (p : Price) :=
  p.pair ≤ c.H ∧ p.late-p.pair ≤ c.G-c.H ∧
  0 ≤ p.firstClip ∧ p.firstClip ≤ c.first ∧
  0 ≤ p.secondClip ∧ p.secondClip ≤ c.second

theorem clip {k x y a b : ℝ} (le : y ≤ x) (ha : 0 ≤ a) (ab : a ≤ b) :
    a * min k x - a * min k y ≤ b*(x-y) := by
  have h : min k x ≤ min k y + (x-y) := by
    rw [← min_add_add_right]
    exact le_min ((min_le_left k x).trans (le_add_of_nonneg_right (sub_nonneg.mpr le)))
      (by linarith [min_le_right k x])
  linarith only [mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_right ab (sub_nonneg.mpr le)]

theorem charge {c : Cap} {p : Price} (ok : c.covers p) {k x y u v : ℝ}
    (hu : u ≤ x) (hv : v ≤ y) :
    p.pay k x y - p.pay k u v ≤
      (c.H+c.first)*(x-u) + (c.G-c.H+c.second)*(y-v) := by
  obtain ⟨pair,late,f0,f,s0,s⟩ := ok
  unfold Price.pay
  linarith only [clip (k := k) hu f0 f,clip (k := k) hv s0 s,
    mul_le_mul_of_nonneg_right pair (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right late (sub_nonneg.mpr hv)]

variable {ι : Type} [Fintype ι]
abbrev History (ι : Type) := List (Finset ι)

def count : History ι → ι → ℕ
  | [], _ => 0
  | s::xs, j => count xs j + if j ∈ s then 1 else 0

def extra (r : ℕ) (xs : History ι) : ℝ :=
  ∑ j, ((count xs j - r : ℕ) : ℝ)

def hits (r : ℕ) (xs : History ι) (s : Finset ι) : ℝ :=
  ∑ j, if j ∈ s ∧ r ≤ count xs j then (1:ℝ) else 0

theorem advance (r : ℕ) (xs : History ι) (s : Finset ι) :
    extra r (s::xs) = extra r xs + hits r xs s := by
  unfold extra hits
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [count]
  by_cases h : j ∈ s
  · simp only [h,ite_true,true_and]
    split <;> norm_cast <;> omega
  · simp [h]

theorem total (xs : History ι) (s : Finset ι) : hits 0 xs s = s.card := by
  simp [hits]

inductive Erases : History ι → History ι → Prop
  | nil : Erases [] []
  | cons {xs ys s t} (prior : Erases xs ys) (keep : t ⊆ s) : Erases (s::xs) (t::ys)

variable {xs ys : History ι}

omit [Fintype ι] in
theorem Erases.count_le (e : Erases xs ys) (j : ι) : count ys j ≤ count xs j := by
  induction e with
  | nil => exact le_rfl
  | cons prior keep ih =>
    rw [count,count]
    exact Nat.add_le_add ih (by split_ifs with h g <;> first | omega | exact (g (keep h)).elim)

theorem Erases.hits_le {s t : Finset ι} (e : Erases xs ys) (keep : t ⊆ s) (r : ℕ) :
    hits r ys t ≤ hits r xs s := by
  apply sum_le_sum
  intro j _
  split_ifs with h g
  · exact le_rfl
  · exact (g ⟨keep h.1,h.2.trans (e.count_le j)⟩).elim
  · exact zero_le_one
  · exact le_rfl

theorem Erases.threshold (e : Erases xs ys) (r : ℕ) :
    extra (r+1) xs - extra (r+1) ys ≤ extra r xs - extra r ys := by
  unfold extra
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  have := e.count_le j
  have bound : count xs j - (r+1) + (count ys j-r) ≤ count xs j-r + (count ys j-(r+1)) :=
    by omega
  have step := (Nat.cast_le (α := ℝ)).mpr bound
  push_cast at step
  linarith only [step]

def earned (p : ℕ → Price) (k : ℝ) : History ι → ℝ
  | [] => 0
  | s::xs => earned p k xs + (p xs.length).pay k (hits 1 xs s) (hits 2 xs s)

omit [Fintype ι] in
theorem Erases.length (e : Erases xs ys) : xs.length = ys.length := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Erases.loss {c : Cap} {p : ℕ → Price} (k : ℝ)
    (e : Erases xs ys) (ok : ∀ i < xs.length, c.covers (p i)) :
    earned p k xs - earned p k ys ≤
      (c.H+c.first)*(extra 1 xs-extra 1 ys) +
      (c.G-c.H+c.second)*(extra 2 xs-extra 2 ys) := by
  induction e with
  | nil => simp [earned]
  | @cons xs ys s t prior keep ih =>
    rw [List.length_cons] at ok
    have head := charge (k := k) (ok _ (Nat.lt_succ_self _))
      (prior.hits_le keep 1) (prior.hits_le keep 2)
    simp only [earned,advance,← prior.length]
    linarith only [head,ih (fun i hi => ok i (Nat.lt_succ_of_lt hi))]

theorem Cap.nonneg (c : Cap) : 0 ≤ c.rate :=
  add_nonneg (add_nonneg c.g0 c.f0) c.s0

theorem Erases.cost {c : Cap} {p : ℕ → Price} (k : ℝ)
    (e : Erases xs ys) (ok : ∀ i < xs.length, c.covers (p i)) :
    earned p k xs - earned p k ys ≤ c.rate*(extra 0 xs-extra 0 ys) := by
  have move := mul_le_mul_of_nonneg_left (e.threshold 1)
    (add_nonneg (sub_nonneg.mpr c.high) c.s0)
  apply le_trans _ (mul_le_mul_of_nonneg_left (e.threshold 0) c.nonneg)
  unfold Cap.rate
  linarith only [e.loss k ok,move]

end
end RadiusHistory.Deletion
#print axioms RadiusHistory.Deletion.Erases.cost

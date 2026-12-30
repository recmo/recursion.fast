import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace RadiusHistory
open Finset
noncomputable section
variable {ι α : Type} [Fintype ι] [Fintype α]

def avg (w f : α → ℝ) := ∑ a, w a * f a

theorem swap (w : α → ℝ) (p : ι → ℝ) (f : α → ι → ℝ) :
    avg w (fun a => avg p (f a)) = avg p (fun j => avg w (fun a => f a j)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem affine {w : α → ℝ} (mass : ∑ a, w a = 1) (f : α → ℝ) (b c : ℝ) :
    avg w (fun a => b * f a + c) = b * avg w f + c := by
  simp only [avg,mul_add,sum_add_distrib,← sum_mul,mass,one_mul,mul_sum]
  exact congrArg (· + c) (sum_congr rfl fun a _ => mul_left_comm _ _ _)

def spread (x : ℝ) := x*(1-x)

theorem coin {w : α → ℝ} (mass : ∑ a, w a = 1) (bit : α → ℝ)
    (binary : ∀ a, bit a = 0 ∨ bit a = 1) (a b : ℝ) :
    avg w (fun u => spread (b * bit u + a)) =
      spread (b * avg w bit + a) - b^2 * spread (avg w bit) := by
  have rep : (fun u => spread (b * bit u + a)) =
      (fun u => (spread (b+a)-spread a) * bit u + spread a) := by
    funext u
    rcases binary u with h|h <;> rw [h] <;> ring_nf
  rw [rep,affine mass]
  unfold spread
  ring

theorem center {w : α → ℝ} (mass : ∑ a, w a = 1) (f : α → ℝ) (c : ℝ) :
    avg w (fun a => (f a-c)^2) =
      avg w (fun a => (f a-avg w f)^2) + (avg w f-c)^2 := by
  have h := affine mass f (2*(avg w f-c)) (c^2-(avg w f)^2)
  have e : (fun a => (f a-c)^2) = fun a =>
      (f a-avg w f)^2 + (2*(avg w f-c)*f a + (c^2-(avg w f)^2)) := by
    funext a
    ring
  rw [e]
  have add (g h : α → ℝ) : avg w (fun a => g a + h a) = avg w g + avg w h := by
    simp only [avg,mul_add,sum_add_distrib]
  rw [add,h]
  ring

/-- A single label drawn from the positive support of the law. -/
structure Law (α ι : Type) [Fintype α] [Fintype ι] where
  w : α → ℝ
  pos : ∀ a, 0 < w a
  mass : ∑ a, w a = 1
  p : ι → ℝ
  bit : α → ι → ℝ
  binary : ∀ a j, bit a j = 0 ∨ bit a j = 1
  eta : ℝ
  variance : ∀ b : ι → ℝ,
    avg w (fun a => (avg p (fun j => b j * (bit a j - avg w (fun u => bit u j))))^2)
      ≤ eta * avg p (fun j => (avg w (fun u => bit u j) * b j)^2)

namespace Law
variable (L : Law α ι)

def y (j : ι) := avg L.w (fun a => L.bit a j)

theorem certain (j : ι) (h : L.y j = 1) (a : α) : L.bit a j = 1 := by
  have z : ∑ u, L.w u * (1-L.bit u j) = 0 := by
    simp only [mul_sub,mul_one,sum_sub_distrib,L.mass]
    exact sub_eq_zero.mpr h.symm
  have nn (u : α) (_ : u ∈ univ) : 0 ≤ L.w u * (1-L.bit u j) :=
    mul_nonneg (L.pos u).le (by rcases L.binary u j with e|e <;> simp [e])
  have e := (sum_eq_zero_iff_of_nonneg nn).mp z a (mem_univ a)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (L.pos a).ne')).symm

def price (j : ι) := L.y j / (1-L.y j)
def reserve (h : ι → ℝ) := avg L.p fun j => L.price j * spread (h j)
def potential (c : ℝ) (h : ι → ℝ) := (avg L.p h-c)^2 + L.eta * L.reserve h

theorem avg_sub (w f g : ι → ℝ) :
    avg w (fun j => f j - g j) = avg w f - avg w g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (w f : ι → ℝ) (c : ℝ) :
    avg w (fun j => c * f j) = c * avg w f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem step (h b : ι → ℝ) (next : α → ι → ℝ)
    (update : ∀ a j, next a j = b j * (L.bit a j - L.y j) + h j)
    (zero : ∀ j, L.y j = 1 → b j = 0) (c : ℝ) :
    avg L.w (fun a => L.potential c (next a)) ≤ L.potential c h := by
  have rep (j : ι) : (fun a => next a j) =
      fun a => b j * L.bit a j + (h j - b j * L.y j) := by
    funext a
    rw [update]
    ring
  have mean : avg L.w (fun a => avg L.p (next a)) = avg L.p h := by
    rw [swap]
    apply congrArg (avg L.p)
    funext j
    rw [rep,affine L.mass]
    unfold y
    ring
  have gain : avg L.w (fun a => (avg L.p (next a)-c)^2) ≤
      L.eta * avg L.p (fun j => (L.y j * b j)^2) + (avg L.p h-c)^2 := by
    rw [center L.mass (fun a => avg L.p (next a)) c,mean]
    apply add_le_add_left
    have e (a) : avg L.p (next a) - avg L.p h =
        avg L.p (fun j => b j * (L.bit a j - L.y j)) := by
      rw [← avg_sub]
      simp_rw [update,add_sub_cancel_right]
    simp_rw [e]
    exact L.variance b
  have spent (j : ι) :
      avg L.w (fun a => L.price j * spread (next a j)) =
        L.price j * spread (h j) - (L.y j * b j)^2 := by
    rw [avg_mul]
    have aux := coin L.mass (fun a => L.bit a j) (fun a => L.binary a j)
      (h j - b j * L.y j) (b j)
    have expand (a) : next a j = b j * L.bit a j + (h j - b j * L.y j) := congrFun (rep j) a
    simp_rw [← expand] at aux
    change _ = spread (b j * L.y j + (h j - b j * L.y j)) - b j ^ 2 * spread (L.y j) at aux
    rw [aux,add_sub_cancel]
    unfold price spread
    by_cases hj : L.y j = 1
    · simp [zero j hj]
    · have ne := sub_ne_zero.mpr (Ne.symm hj)
      field_simp
  have pay : avg L.w (fun a => L.reserve (next a)) =
      L.reserve h - avg L.p (fun j => (L.y j * b j)^2) := by
    unfold reserve
    rw [swap L.w L.p (fun a j => L.price j * spread (next a j))]
    simp_rw [spent]
    rw [avg_sub]
  have add (f g : α → ℝ) : avg L.w (fun a => f a + g a) = avg L.w f + avg L.w g := by
    simp only [avg,mul_add,sum_add_distrib]
  unfold potential
  rw [add,avg_mul,pay]
  linarith

/-- f j k is the terminal payoff at j after k more hits. -/
def shift (f : ι → ℕ → ℝ) (a : α) (j : ι) (k : ℕ) :=
  if L.bit a j = 1 then f j (k+1) else f j k

def future : ℕ → (ι → ℕ → ℝ) → (ι → ℝ)
  | 0, f => fun j => f j 0
  | n+1, f => fun j => avg L.w (fun a => future n (L.shift f a) j)

def draws : ℕ → (ι → ℕ → ℝ) → ((ι → ℝ) → ℝ) → ℝ
  | 0, f, pay => pay (fun j => f j 0)
  | n+1, f, pay => avg L.w (fun a => draws n (L.shift f a) pay)

theorem expected (n : ℕ) (f : ι → ℕ → ℝ) :
    L.draws n f (avg L.p) = avg L.p (L.future n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [draws,future]
    simp_rw [ih]
    exact swap L.w L.p (fun a => L.future n (L.shift f a))

theorem site (n : ℕ) (f g : ι → ℕ → ℝ) (j : ι) (e : ∀ k, f j k = g j k) :
    L.future n f j = L.future n g j := by
  induction n generalizing f g with
  | zero => exact e 0
  | succ n ih =>
    rw [future,future]
    apply congrArg (avg L.w)
    funext a
    exact ih _ _ (by simp [shift,e])

theorem transition (n : ℕ) (f : ι → ℕ → ℝ) :
    ∃ b : ι → ℝ, (∀ a j, L.future n (L.shift f a) j =
      b j * (L.bit a j - L.y j) + L.future (n+1) f j) ∧
      (∀ j, L.y j = 1 → b j = 0) := by
  let base := L.future n f
  let hit := L.future n (fun j k => f j (k+1))
  let b := fun j => if L.y j = 1 then 0 else hit j - base j
  refine ⟨b,?_,fun j h => by simp [b,h]⟩
  intro a j
  let offset := if L.y j = 1 then hit j else base j
  have rep (u : α) : L.future n (L.shift f u) j = b j * L.bit u j + offset := by
    rcases L.binary u j with e|e
    · have h : L.y j ≠ 1 := fun h => zero_ne_one (e.symm.trans (L.certain j h u))
      rw [L.site n _ f j (by simp [shift,e])]
      simp [e,offset,h,base]
    · rw [L.site n _ (fun i k => f i (k+1)) j (by simp [shift,e])]
      change hit j = _
      by_cases h : L.y j = 1 <;> simp [e,offset,b,h]
  rw [future]
  simp_rw [rep]
  rw [affine L.mass]
  unfold y
  ring

theorem history (n : ℕ) (f : ι → ℕ → ℝ) (binary : ∀ j k, f j k = 0 ∨ f j k = 1)
    (c : ℝ) : L.draws n f (fun h => (avg L.p h-c)^2) ≤ L.potential c (L.future n f) := by
  induction n generalizing f with
  | zero =>
    have e : L.reserve (L.future 0 f) = 0 := by
      apply sum_eq_zero
      intro j _
      rcases binary j 0 with h|h <;> simp [future,spread,h]
    rw [potential,e,mul_zero,add_zero]
    exact le_rfl
  | succ n ih =>
    obtain ⟨b,update,zero⟩ := L.transition n f
    rw [draws]
    apply le_trans _ (L.step _ b (fun a => L.future n (L.shift f a)) update zero c)
    apply sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (L.pos a).le
    apply ih
    intro j k
    unfold shift
    split <;> apply binary

def threshold (t : ℕ) (_ : ι) (k : ℕ) : ℝ := if t ≤ k then 1 else 0

def tail (n t : ℕ) (j : ι) := L.future n (threshold t) j

theorem tail_step (n t : ℕ) (j : ι) :
    L.tail (n+1) t j = L.y j * L.tail n (t-1) j + (1-L.y j) * L.tail n t j := by
  let d := L.tail n (t-1) j - L.tail n t j
  have rep (a : α) : L.future n (L.shift (threshold t) a) j =
      d * L.bit a j + L.tail n t j := by
    rcases L.binary a j with e|e
    · rw [L.site n _ (threshold t) j (by simp [shift,e]),e,mul_zero,zero_add]
      rfl
    · rw [L.site n _ (threshold (t-1)) j (by
        intro k
        simp only [shift,e,ite_true,threshold]
        simp only [Nat.sub_le_iff_le_add]),e,mul_one]
      exact (sub_add_cancel _ _).symm
  change L.future (n+1) (threshold t) j = _
  rw [future]
  simp_rw [rep]
  rw [affine L.mass]
  unfold d y
  ring

theorem tail_zero (n : ℕ) (j : ι) : L.tail n 0 j = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tail_step,Nat.zero_sub,ih]
    ring

theorem tail_one (n : ℕ) (j : ι) : L.tail n 1 j = 1-(1-L.y j)^n := by
  induction n with
  | zero => simp [tail,future,threshold]
  | succ n ih =>
    rw [tail_step,ih,show 1-1 = (0:ℕ) by decide,tail_zero,pow_succ]
    ring

theorem tail_two (n : ℕ) (j : ι) :
    L.tail n 2 j = 1-(1-L.y j)^n-n*L.y j*(1-L.y j)^(n-1) := by
  induction n with
  | zero => simp [tail,future,threshold]
  | succ n ih =>
    rw [tail_step,ih,show 2-1 = (1:ℕ) by decide,tail_one,Nat.succ_sub_one,
      Nat.cast_succ,pow_succ]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one,pow_succ]
      ring

theorem threshold_variance (n t : ℕ) :
    L.draws n (threshold t) (fun h => (avg L.p h - avg L.p (L.tail n t))^2) ≤
    L.eta * avg L.p (fun j => L.price j * spread (L.tail n t j)) := by
  have bin (j : ι) (k : ℕ) : threshold t j k = 0 ∨ threshold t j k = 1 := by
    unfold threshold
    split <;> simp
  have h := L.history n (threshold t) bin (avg L.p (L.tail n t))
  unfold potential at h
  unfold tail at *
  simpa only [reserve,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] using h

end Law
end
end RadiusHistory
#print axioms RadiusHistory.Law.threshold_variance
#print axioms RadiusHistory.Law.tail_one
#print axioms RadiusHistory.Law.tail_two

import RadiusDeletion
import Mathlib.Data.Nat.Choose.Basic

namespace RadiusHistory.Deletion
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type}

/-- Lists store the most recent slot first. -/
def retain (s : α → Finset ι) : List α → History ι
  | [] => []
  | a::xs => (if a ∈ xs then ∅ else s a) :: retain s xs

def pairs : List α → ℕ
  | [] => 0
  | a::xs => pairs xs + xs.count a

theorem erases (s : α → Finset ι) (xs : List α) : Erases (xs.map s) (retain s xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    rw [List.map_cons,retain]
    exact .cons ih (by split <;> simp)

variable [Fintype ι]

theorem removed (s : α → Finset ι) {m : ℕ} (size : ∀ a, (s a).card = m) (xs : List α) :
    extra 0 (xs.map s) - extra 0 (retain s xs) ≤ (m:ℝ) * pairs xs := by
  induction xs with
  | nil => simp [retain,pairs]
  | cons a xs ih =>
    simp only [List.map_cons,retain,advance,total,size,pairs,Nat.cast_add]
    split
    · rename_i h
      have g : (1:ℝ) ≤ xs.count a := by exact_mod_cast List.count_pos_iff.mpr h
      simp only [card_empty,Nat.cast_zero]
      linarith only [ih,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) m)]
    · rw [size]
      linarith only [ih,mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
        (Nat.cast_nonneg (α := ℝ) (xs.count a))]

variable [Fintype α]

def iid (w : α → ℝ) : ℕ → (List α → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => avg w (fun a => iid w n (fun xs => f (a::xs)))

variable {w : α → ℝ}

theorem iid_affine (mass : ∑ a, w a = 1) (n : ℕ) (f : List α → ℝ) (a b : ℝ) :
    iid w n (fun xs => a*f xs+b) = a*iid w n f+b := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [iid,ih]
    exact affine mass _ a b

theorem iid_mono (hw : ∀ a, 0 ≤ w a) (n : ℕ) {f g : List α → ℝ}
    (h : ∀ xs, xs.length = n → f xs ≤ g xs) : iid w n f ≤ iid w n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [iid,iid]
    apply sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (hw a)
    exact ih fun xs hx => h (a::xs) (by simp [hx])

theorem iid_add (w : α → ℝ) (n : ℕ) (f g : List α → ℝ) :
    iid w n (fun xs => f xs+g xs) = iid w n f + iid w n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [iid,ih,avg,mul_add,sum_add_distrib]
theorem iid_count (mass : ∑ a, w a = 1) (a : α) (n : ℕ) :
    iid w n (fun xs => (xs.count a:ℝ)) = n*w a := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    rw [iid]
    have step (b : α) :
        iid w n (fun xs => ((b::xs).count a:ℝ)) = n*w a + if b = a then 1 else 0 := by
      have e := iid_affine mass n (fun xs => (xs.count a:ℝ)) 1 (if b = a then 1 else 0)
      simpa [List.count_cons,ih] using e
    simp_rw [step]
    simp [avg,mul_add,sum_add_distrib,← sum_mul,mass,add_mul,mul_ite]

theorem iid_pairs (mass : ∑ a, w a = 1) (n : ℕ) :
    iid w n (fun xs => (pairs xs:ℝ)) = n.choose 2 * ∑ a, w a ^ 2 := by
  induction n with
  | zero => simp [iid,pairs]
  | succ n ih =>
    rw [iid]
    have step (a : α) : iid w n (fun xs => (pairs (a::xs):ℝ)) =
        n.choose 2 * (∑ a, w a ^ 2) + n*w a := by
      simp only [pairs,Nat.cast_add]
      rw [iid_add,ih,iid_count mass]
    simp_rw [step]
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,add_mul]
    unfold avg
    rw [show (fun a => w a * ((n.choose 2:ℝ) * (∑ a, w a ^ 2) + n*w a)) =
        (fun a => w a * ((n.choose 2:ℝ) * (∑ a, w a ^ 2)) + (n:ℝ)*w a^2)
      from funext fun _ => by ring]
    rw [sum_add_distrib,← sum_mul,mass,one_mul,← mul_sum,add_comm]

theorem independent (s : α → Finset ι) {m : ℕ} (size : ∀ u, (s u).card = m)
    (mass : ∑ u, w u = 1) (pos : ∀ u, 0 ≤ w u) {c : Cap} {p : ℕ → Price}
    (n : ℕ) (k base : ℝ) (ok : ∀ i < n, c.covers (p i))
    (bound : ∀ xs : List α, xs.length = n → base + earned p k (retain s xs) ≤ 280) :
    iid w n (fun xs => base + earned p k (xs.map s)) ≤
      280 + c.rate*m*n.choose 2*(∑ u, w u^2) := by
  have cmp := iid_mono pos n (f := fun xs => base + earned p k (xs.map s))
      (g := fun xs => c.rate*m*(pairs xs:ℝ)+280) (by
    intro xs len
    have loss := (erases s xs).cost (c:=c) (p:=p) k (by simpa [len] using ok)
    have rm := mul_le_mul_of_nonneg_left (removed s size xs) c.nonneg
    linarith only [loss,rm,bound xs len])
  rw [iid_affine mass n (fun xs => (pairs xs:ℝ)) (c.rate*m) 280, iid_pairs mass] at cmp
  linarith only [cmp]

#print axioms independent

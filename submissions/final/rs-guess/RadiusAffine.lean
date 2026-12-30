import RadiusSign

namespace RadiusAffine
open Finset RadiusDigits RadiusAlign RadiusSign RadiusResidual

theorem scalar (b : ℕ) (x : ℕ → ℕ) :
    b * column x = column (fun i => b*x i) := by
  simp only [column,pack,mul_sum]
  exact sum_congr rfl fun _ _ => by ac_rfl

theorem constCol (b : ℕ) : b * column (fun _ => 1) = column (fun _ => b) := by
  rw [scalar]
  simp only [mul_one]

theorem sub (x y : ℕ → ℕ) (h : ∀ i ∈ lanes, y i ≤ x i) :
    column x - column y = column (fun i => x i - y i) := by
  apply Nat.sub_eq_of_eq_add
  unfold column
  rw [RadiusDigits.add]
  exact sum_congr rfl fun j hj =>
    congrArg (fun z => B^atLane j * z) (Nat.sub_add_cancel (h j hj)).symm

variable {ι : Type} (s : Finset ι) (x : ι → ℕ → ℕ)

def dot (b : ι → ℕ) (i : ℕ) := ∑ k ∈ s, b k * x k i

theorem weighted (b : ι → ℕ) :
    (∑ k ∈ s, b k * column (x k)) = column (dot s x b) := by
  simp only [dot,column,pack,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

theorem bound (hs : s.card ≤ 4096) (hx : ∀ k ∈ s, ∀ i ∈ lanes, x k i ≤ 2^63)
    (b : ι → ℕ) (hb : ∀ k ∈ s, b k ≤ 2^80) (i : ℕ) (hi : i ∈ lanes) :
    dot s x b i ≤ 2^155 := by
  apply le_trans (sum_le_sum (fun k hk => Nat.mul_le_mul (hb k hk) (hx k hk i hi)))
  rw [sum_const,nsmul_eq_mul]
  exact le_trans (Nat.mul_le_mul_right _ hs) (by decide)

def S : ℕ := 1000000^2

def value (b : ℕ) (p n : ι → ℕ) (i : ℕ) :=
  b + S * dot s x p i - S * dot s x n i

def affine (b : ℕ) (p n : ι → ℕ) :=
  b * column (fun _ => 1) + S * (∑ k ∈ s, p k * column (x k)) -
    S * (∑ k ∈ s, n k * column (x k))

theorem enough (b u v : ℕ)
    (hb : H-1 ≤ b+S*2^144 ∧ b ≤ H-1+S*2^144)
    (hu : u ≤ 2^155) (hv : v ≤ 2^155) :
    S*v ≤ b ∧ H-1 ≤ b + S*u - S*v + 2^200 ∧ b + S*u - S*v ≤ H-1+2^200 := by
  unfold H S at *
  omega

theorem enclosed (hs : s.card ≤ 4096) (hx : ∀ k ∈ s, ∀ i ∈ lanes, x k i ≤ 2^63)
    (b : ℕ) (hb : H-1 ≤ b+S*2^144 ∧ b ≤ H-1+S*2^144)
    (p n : ι → ℕ) (hp : ∀ k ∈ s, p k ≤ 2^80) (hn : ∀ k ∈ s, n k ≤ 2^80) :
    affine s x b p n = column (value s x b p n) ∧
    ∀ i ∈ lanes, H-1 ≤ value s x b p n i + 2^200 ∧ value s x b p n i ≤ H-1+2^200 := by
  have fit (i) (hi : i ∈ lanes) := enough b _ _ hb
    (bound s x hs hx p hp i hi) (bound s x hs hx n hn i hi)
  refine ⟨?_,fun i hi => (fit i hi).2⟩
  rw [affine,constCol,weighted,weighted,scalar,scalar]
  unfold column
  rw [RadiusDigits.add]
  exact sub (fun i => b + S * dot s x p i) (fun i => S * dot s x n i)
    (fun i hi => le_trans (fit i hi).1 (Nat.le_add_right _ _))

theorem room {κ : Type} (t : Finset κ) (w : κ → ℕ)
    (ht : t.card ≤ 4096) (hw : ∀ k ∈ t, w k ≤ 2^63) :
    2^200 + G*G*(∑ k ∈ t, w k) < H-1 := by
  have h : ∑ k ∈ t, w k ≤ 4096 * 2^63 := by
    apply le_trans (sum_le_sum hw)
    rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ ht
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) (by decide)

end RadiusAffine
#print axioms RadiusAffine.enclosed
#print axioms RadiusAffine.room

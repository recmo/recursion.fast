import RadiusDigits
import RadiusPositions

namespace RadiusAlign
open Finset RadiusDigits RadiusPositions

def B : ℕ := 2^224
def lanes := range 16
def atLane := pos 4
def double (i : ℕ) := 2*atLane i
def rev (i : ℕ) := 40-atLane i
def column := pack B lanes atLane

def align (x : ℕ) :=
  let d := (x >>> 72) &&& pack B lanes double (fun _ => 2^98-1)
  ((d * pack B lanes rev (fun _ => 1)) >>> (224*40)) &&&
    pack B lanes atLane (fun _ => 2^98-1)

theorem inj : Set.InjOn atLane lanes := by
  intro i hi j hj h
  have he : pos 4 i + pos 4 i = 2*pos 4 j := by
    change pos 4 i = pos 4 j at h
    omega
  exact (diagonal 4 i i j (mem_range.mp hi) (mem_range.mp hi) (mem_range.mp hj) he).1

theorem small {c : ℕ → ℕ} (h : ∀ i ∈ lanes, c i < 2^98) : ∑ i ∈ lanes, c i < B := by
  apply lt_of_le_of_lt (sum_le_sum (fun i hi => (h i hi).le))
  rw [sum_const,lanes,card_range,nsmul_eq_mul]
  decide

theorem pairs {c : ℕ × ℕ → ℕ} (h : ∀ i ∈ lanes ×ˢ lanes, c i < 2^170) :
    ∑ i ∈ lanes ×ˢ lanes, c i < B := by
  apply lt_of_le_of_lt (sum_le_sum (fun i hi => (h i hi).le))
  rw [sum_const,card_product,lanes,card_range,nsmul_eq_mul]
  decide

theorem restore {c : ℕ → ℕ} (h : ∀ i ∈ lanes, c i < 2^98) :
    ((pack B lanes double c * pack B lanes rev (fun _ => 1)) >>> (224*40)) &&&
      pack B lanes atLane (fun _ => 2^98-1) = column c := by
  rw [RadiusDigits.mul]
  apply mask (b := 224) (u := 0) (o := 40) (w := 98) (by decide) (by decide)
    inj (small (fun _ _ => by decide)) (small h) h
  intro i hi
  simp only [pow_zero,Nat.div_one,mul_one]
  apply present _ (pairs _) (i,i) (mem_product.mpr ⟨hi,hi⟩)
  · intro j hj
    obtain ⟨hl,hr⟩ := mem_product.mp hj
    constructor
    · intro he
      obtain ⟨x,y⟩ := mirror 4 j.1 j.2 i (mem_range.mp hl) (mem_range.mp hr)
        (mem_range.mp hi) he
      exact Prod.ext x y
    · intro eq
      subst j
      have := max_pos 4 i
      simp only [double,rev,atLane]
      omega
  · intro j hj
    exact lt_trans (h _ (mem_product.mp hj).1) (by decide)

theorem extract {c : ℕ × ℕ → ℕ} (h : ∀ i ∈ lanes ×ˢ lanes, c i < 2^170) :
    align (pack B (lanes ×ˢ lanes) (fun j => atLane j.1 + atLane j.2) c) =
      column (fun i => c (i,i)/2^72) := by
  have size (i : ℕ) (hi : i ∈ lanes) : c (i,i)/2^72 < 2^98 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^72)).mpr (h _ (mem_product.mpr ⟨hi,hi⟩))
  have hd : Set.InjOn double lanes := fun i hi j hj e =>
    inj hi hj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e)
  unfold align
  rw [← restore size]
  suffices eq : (pack B (lanes ×ˢ lanes) (fun j => atLane j.1 + atLane j.2) c >>> 72) &&&
      pack B lanes double (fun _ => 2^98-1) =
      pack B lanes double (fun i => c (i,i)/2^72) by rw [eq]
  apply mask (b := 224) (u := 72) (o := 0) (w := 98) (by decide) (by decide)
    hd (small (fun _ _ => by decide)) (small size) size
  intro i hi
  rw [zero_add]
  congr 1
  apply present _ (pairs h) (i,i) (mem_product.mpr ⟨hi,hi⟩)
  intro j hj
  obtain ⟨hl,hr⟩ := mem_product.mp hj
  constructor
  · intro he
    obtain ⟨x,y⟩ := diagonal 4 j.1 j.2 i (mem_range.mp hl) (mem_range.mp hr)
      (mem_range.mp hi) he
    exact Prod.ext x y
  · intro eq
    subst j
    exact (two_mul _).symm

theorem products (x y u v : ℕ → ℕ)
    (h : ∀ i ∈ lanes, ∀ j ∈ lanes, x i*y j+u i*v j < 2^170) :
    align (column x * column y + column u * column v) =
      column (fun i => (x i*y i+u i*v i)/2^72) := by
  unfold column
  rw [RadiusDigits.mul,RadiusDigits.mul,RadiusDigits.add]
  apply extract
  exact fun j hj => h _ (mem_product.mp hj).1 _ (mem_product.mp hj).2

end RadiusAlign
#print axioms RadiusAlign.products

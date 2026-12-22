import PackedDigits

namespace Packed674.Layer
open RecursionFast Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

def bucket (l : Layer) := (2^40 + l.count - 1)/l.count

def digits (l : Layer) (S : Finset Nat) :=
  univ.filter fun k : Fin (2^40) => k.val * l.count / 2^40 ∈ S

theorem digits_card (l : Layer) (S : Finset Nat) : (l.digits S).card ≤ S.card * l.bucket := by
  have pos : 0 < l.bucket := by cases l <;> decide
  let f : ↥(l.digits S) → ↥S × Fin l.bucket := fun x =>
    (⟨x.val.val * l.count / 2^40,(mem_filter.mp x.property).2⟩,
      ⟨x.val.val % l.bucket,Nat.mod_lt _ pos⟩)
  have inj : Function.Injective f := by
    intro x y he
    have same := congrArg (fun p => p.1.val) he
    have low := congrArg (fun p => p.2.val) he
    simp only [f] at same low
    apply Subtype.ext
    apply Fin.ext
    generalize x.val.val = a at same low ⊢
    generalize y.val.val = b at same low ⊢
    cases l <;> norm_num [bucket,count] at same low <;> omega
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f inj

def block (l : Layer) (S : Finset Nat) (n : Nat) :=
  univ.filter fun d : Digest => ∀ j < n, digit40 ⟨d.toArray⟩ j * l.count / 2^40 ∈ S

def digitAt (b : ByteArray) (j : Nat) : Fin (2^40) := ⟨digit40 b j,Nat.mod_lt _ (by decide)⟩

theorem block_card (l : Layer) (S : Finset Nat) (n : Nat) (fit : 5*n ≤ 32) :
    (l.block S n).card ≤ (S.card*l.bucket)^n * 256^(32-5*n) := by
  let f : ↥(l.block S n) → (Fin n → ↥(l.digits S)) × (Fin (32-5*n) → Fin 256) := fun d =>
    (fun j => ⟨digitAt ⟨d.val.toArray⟩ j.val,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp d.property).2 _ j.isLt⟩⟩,
      fun j => (d.val[5*n+j.val]'(by omega)).toFin)
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Vector.ext
    intro k hk
    by_cases small : k < 5*n
    · have eq : ∀ j < n, digit40 ⟨x.val.toArray⟩ j = digit40 ⟨y.val.toArray⟩ j :=
        fun j hj => congrArg (fun p => (p.1 ⟨j,hj⟩).val.val) he
      have hw := digits_inj eq k small
      rw [getElem!_pos _ _ (by simpa [ByteArray.size] using hk),getElem!_pos _ _ (by simpa [ByteArray.size] using hk)] at hw
      exact hw
    · have hw := congrArg (fun p => p.2 ⟨k-5*n,by omega⟩) he
      apply UInt8.toFin_inj.mp
      simpa only [f,Nat.add_sub_of_le (Nat.le_of_not_gt small)] using hw
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (digits_card l S) n))

end
end Packed674.Layer

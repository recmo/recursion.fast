import OpeningTrace76Run

-- Adapt JointDraw to the 14/11/9 requests and actual ragged domains.
namespace Trial.Entry.Opening.Trace.Draw
open Packed674
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Machine
open Layer (firstBytes digitAt digit40 digits_inj first_get first_tail little_inj)
open Machine.Future (inside risk supported_sum)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def bucket (l : Layer) := (2^40 + (sites l) - 1)/(sites l)

def digits (l : Layer) (S : Finset Nat) :=
  univ.filter fun k : Fin (2^40) => k.val * (sites l) / 2^40 ∈ S

theorem digits_card (l : Layer) (S : Finset Nat) : (digits l S).card ≤ S.card * (bucket l) := by
  have pos : 0 < (bucket l) := by cases l <;> decide
  let f : ↥(digits l S) → ↥S × Fin (bucket l) := fun x =>
    (⟨x.val.val * (sites l) / 2^40,(mem_filter.mp x.property).2⟩,
      ⟨x.val.val % (bucket l),Nat.mod_lt _ pos⟩)
  have inj : Function.Injective f := by
    intro x y he
    have same := congrArg (fun p => p.1.val) he
    have low := congrArg (fun p => p.2.val) he
    simp only [f] at same low
    apply Subtype.ext
    apply Fin.ext
    generalize x.val.val = a at same low ⊢
    generalize y.val.val = b at same low ⊢
    cases l <;> norm_num [bucket,sites,Layer.idx,Recovered.domains] at same low <;> omega
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f inj

def block (l : Layer) (S : Finset Nat) (n : Nat) :=
  univ.filter fun d : Digest => ∀ j < n, digit40 ⟨d.toArray⟩ j * (sites l) / 2^40 ∈ S

theorem block_card (l : Layer) (S : Finset Nat) (n : Nat) (fit : 5*n ≤ 32) :
    (block l S n).card ≤ (S.card*(bucket l))^n * 256^(32-5*n) := by
  let f : ↥(block l S n) → (Fin n → ↥(digits l S)) × (Fin (32-5*n) → Fin 256) := fun d =>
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
def firstBlockAt (l : Layer) (limit : Nat) (S : Finset Nat) :=
  univ.filter fun d : Digest => Wire.ticket d < limit ∧
    ∀ j < 4, digit40 (firstBytes d) j * (sites l) / 2^40 ∈ S

theorem first_card_at (l : Layer) (limit : Nat) (S : Finset Nat) :
    (firstBlockAt l limit S).card ≤ (S.card*(bucket l))^4 * limit * 256^4 := by
  let f : ↥(firstBlockAt l limit S) → ((Fin 4 → ↥(digits l S)) × Fin limit) × (Fin 4 → Fin 256) :=
    fun d => ((fun j => ⟨digitAt (firstBytes d.val) j.val,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp d.property).2.2 _ j.isLt⟩⟩,
      ⟨Wire.ticket d.val,(mem_filter.mp d.property).2.1⟩),fun j => (d.val[28+j.val]'(by omega)).toFin)
  have inj : Function.Injective f := by
    intro x y he
    have eq : ∀ j < 4, digit40 (firstBytes x.val) j = digit40 (firstBytes y.val) j :=
      fun j hj => congrArg (fun p => (p.1.1 ⟨j,hj⟩).val.val) he
    have ticket : Wire.ticket x.val = Wire.ticket y.val := congrArg (fun p => p.1.2.val) he
    apply Subtype.ext
    apply Vector.ext
    intro k hk
    by_cases small : k < 16
    · simpa only [first_get _ _ small] using digits_inj eq k (by omega)
    by_cases fee : k < 24
    · have hw := little_inj _ _ 16 8 ticket (k-16) (by omega)
      rw [show 16+(k-16) = k by omega,getElem!_pos _ _ (by simpa [ByteArray.size] using hk),
        getElem!_pos _ _ (by simpa [ByteArray.size] using hk)] at hw
      exact hw
    by_cases tail : k < 28
    · simpa only [first_tail _ _ (by omega : 24 ≤ k) tail] using digits_inj eq (k-8) (by omega)
    have hw := congrArg (fun p => p.2 ⟨k-28,by omega⟩) he
    apply UInt8.toFin_inj.mp
    simpa only [f,show 28+(k-28) = k by omega] using hw
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (digits_card l S) 4)))

def more (l : Layer) (bad : List Nat → Prop) : Nat → Digest → List Nat → Future
  | 0,_,ps => .done (decide (bad (ps.take (queries l))))
  | n+1,d,ps => .ask (digestBytes d) fun b =>
      more l bad n b (ps ++ positions l ⟨b.toArray⟩ 6)

def capacity (l : Layer) (m : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,k =>
    let used := min 6 ((queries l)-k)
    (m*(bucket l))^used * 256^(32-5*used) * capacity l m n (k+6)

theorem position_mem {l : Layer} {S : Finset Nat} {b : ByteArray} {n k : Nat}
    (h : inside S ((positions l b n).take k)) :
    ∀ j < min n k, digit40 b j * (sites l) / 2^40 ∈ S := by
  intro j hj
  apply h
  have len : (positions l b n).length = n := by simp [positions]
  refine List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take,len]; omega,?_⟩
  simp [List.getElem_take,positions,digit40]

end
end Trial.Entry.Opening.Trace.Draw

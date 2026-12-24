import PackedBucket

namespace Packed674.Layer
open RecursionFast Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

def firstBytes (d : Digest) :=
  let b := ByteArray.mk d.toArray
  b.extract 0 16 ++ b.extract 24 32

def firstBlock (l : Layer) (S : Finset Nat) :=
  univ.filter fun d : Digest => Wire.ticket d < l.threshold ∧
    ∀ j < 4, digit40 (firstBytes d) j * l.count / 2^40 ∈ S

theorem first_get (d : Digest) (i : Nat) (hi : i < 16) :
    (firstBytes d)[i]! = d[i]'(by omega) := by
  let b := ByteArray.mk d.toArray
  have hb : b.size = 32 := d.size_toArray
  have len : (b.extract 0 16).size = 16 := by rw [ByteArray.size_extract,hb]; decide
  change (b.extract 0 16 ++ b.extract 24 32)[i]! = _
  rw [getElem!_pos _ _ (by rw [ByteArray.size_append,len]; omega),
    ByteArray.getElem_append_left (by omega),ByteArray.getElem_extract]
  simp only [Nat.zero_add]
  rfl

theorem first_tail (d : Digest) (i : Nat) (lo : 24 ≤ i) (hi : i < 28) :
    (firstBytes d)[i-8]! = d[i]'(by omega) := by
  let b := ByteArray.mk d.toArray
  have hb : b.size = 32 := d.size_toArray
  have len : (b.extract 0 16).size = 16 := by rw [ByteArray.size_extract,hb]; decide
  change (b.extract 0 16 ++ b.extract 24 32)[i-8]! = _
  rw [getElem!_pos _ _ (by rw [ByteArray.size_append,len,ByteArray.size_extract,hb]; omega),
    ByteArray.getElem_append_right (by omega),ByteArray.getElem_extract]
  simp only [len,show 24+(i-8-16) = i by omega]
  rfl

theorem first_card (l : Layer) (S : Finset Nat) :
    (l.firstBlock S).card ≤ (S.card*l.bucket)^4 * l.threshold * 256^4 := by
  let f : ↥(l.firstBlock S) → ((Fin 4 → ↥(l.digits S)) × Fin l.threshold) × (Fin 4 → Fin 256) :=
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

end
end Packed674.Layer

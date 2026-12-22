import Lvm6FSGroupT
import PackedTranscript
import PackedBatch

namespace Packed674
open LeanVM.Parameters Lvm Lvm.E2V Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32 Finset
noncomputable section

def limbs (x : E2) : Fin 4 → K :=
  ![lo32K x.re, hi32K x.re, lo32K x.im, hi32K x.im]

theorem limbs_low (x : E2) (i : Fin 4) : limbs x i ∈ Lvm6.Subfield32.low := by
  fin_cases i
  · exact lo32K_mem_low _
  · exact hi32K_mem_low _
  · exact lo32K_mem_low _
  · exact hi32K_mem_low _

def decode (z : Idx → E2) (i : Addr) : K :=
  let p := address.symm i
  limbs (z p.1) p.2

theorem decode_low (z : Idx → E2) (i : Addr) : decode z i ∈ Lvm6.Subfield32.low :=
  limbs_low _ _

theorem pack_decode (z : Idx → E2) : pack (decode z) = z := by
  funext j
  simp only [pack, decode, Equiv.symm_apply_apply]
  have h (x : K) : ofK2 (lo32K x) + ofK2 g * ofK2 (hi32K x) = ofK2 x := by
    rw [← map_mul, ← map_add, ← eq_lo32K_add_hi32K]
  have hy : Y = omegaE2 := by
    change (⟨FK.toBF64 0, FK.toBF64 1⟩ : E2) = ⟨0,1⟩
    rw [FK.toBF64_zero, FK.toBF64_one]
  change ofK2 (lo32K (z j).re) + ofK2 g * ofK2 (hi32K (z j).re) +
    Y * (ofK2 (lo32K (z j).im) + ofK2 g * ofK2 (hi32K (z j).im)) = z j
  rw [h, h, hy, mul_comm]
  exact (eq_re_add_im _).symm

theorem decode_pack (q : Addr → K) (hq : ∀ i, q i ∈ Lvm6.Subfield32.low) :
    decode (pack q) = q := by
  funext i
  obtain ⟨⟨j,k⟩, rfl⟩ := address.surjective i
  apply (algebraMap K E2).injective
  rw [← show ofK2 = algebraMap K E2 from rfl, unpack _ (decode_low _) j k,
    pack_decode, ← unpack _ hq j k]

theorem decoded_batch_bound (z : Idx → E2) (w : Addr → E2) (t a b c : E2)
    (h : t ≠ ∑ i, w i * ofK2 (decode z i)) :
    (univ.filter fun r : E2 =>
      (∑ k, inferred sigma t a b c k * r ^ k.val) =
      ∑ j, (∑ k : Fin 4, r ^ k.val * column w j k) * z j).card ≤ 3 := by
  simpa only [pack_decode] using packed_batch_bound (decode z) (decode_low z) w t a b c h

-- Count accepted ground draws including the independent 64-bit fee lane.
-- Fix the extracted candidate and all three answers before this draw.
theorem paid_batch_bound (z : Idx → E2) (w : Addr → E2) (t a b c : E2)
    (h : t ≠ ∑ i, w i * ofK2 (decode z i)) :
    2^139 * (univ.filter fun d : E =>
      Lvm6.powOKT (Wire.fee 4) d ∧
      (∑ k, inferred sigma t a b c k * (e2OfE d) ^ k.val) =
      ∑ j, (∑ k : Fin 4, (e2OfE d) ^ k.val * column w j k) * z j).card ≤
    1895 * 2^192 := by
  let bad := fun r : E2 => (∑ k, inferred sigma t a b c k * r ^ k.val) =
      ∑ j, (∑ k : Fin 4, r ^ k.val * column w j k) * z j
  rw [Lvm6.card_powOKT_prod (T := Wire.fee 4) (by decide) bad]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (decoded_batch_bound z w t a b c h)))
    (by decide)

end
end Packed674

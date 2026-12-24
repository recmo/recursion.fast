import PackedPairCharge

namespace Packed674.Wire
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Whir4Ext LeanVM.Parameters Finset Packed674.Machine
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000
set_option exponentiation.threshold 1024

-- After the first digest is known, reserve the exact fraction of
-- second digests that would complete a bad pair.
def credit (S : Finset (Digest × Digest)) (a : Digest) : ℝ≥0 :=
  (∑ b : Digest, if (a,b) ∈ S then (1 : ℝ≥0) else 0) / 2^256

theorem credit_total (S : Finset (Digest × Digest)) :
    ∑ a : Digest, credit S a = (S.card : ℝ≥0) / 2^256 := by
  let f := fun p : Digest × Digest => if p ∈ S then (1 : ℝ≥0) else 0
  unfold credit
  rw [← sum_div]
  have e := Fintype.sum_prod_type f
  change (∑ a : Digest, ∑ b : Digest, f (a,b)) / _ = _
  rw [← e]
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter]

theorem credit_nn (n : Nat) (h : n * 2^139 ≤ 1895 * 2^512) :
    (n : ℝ≥0) / 2^256 ≤ ε4_nn * 2^256 := by
  have hn : (n : ℝ) * 2^139 ≤ 1895 * 2^512 := by exact_mod_cast h
  rw [← NNReal.coe_le_coe]
  unfold ε4_nn
  push_cast
  norm_num [epsIBNum4_120]
  linarith

theorem first_charge (price : Nat) (bad : Finset (E2 × E2))
    (h : bad.card ≤ price * 2^128) :
    ∑ a : Digest, credit (pairCharge price bad) a ≤ ε4_nn * 2^256 := by
  rw [credit_total]
  exact credit_nn _ (pair_budget price bad h)

theorem second_charge (S : Finset (Digest × Digest)) (a : Digest) :
    (∑ b : Digest, if (a,b) ∈ S then (1 : ℝ≥0) else 0) = credit S a * 2^256 := by
  rw [credit,div_mul_cancel₀ _ (by norm_num : (2 : ℝ≥0)^256 ≠ 0)]

theorem charge_step (f : Log → ℝ≥0) (L : Log) (q : ByteArray)
    (prior next : Digest → ℝ≥0)
    (rise : ∀ a, clean f (L ++ [(q,a)]) + prior a ≤ f L + next a)
    (cost : ∑ a, next a ≤ (∑ a, prior a) + (if Quiet L q then ε4_nn else 0) * 2^256) :
    ∑ a : Digest, clean f (L ++ [(q,a)]) ≤
      (f L + if Quiet L q then ε4_nn else 0) * 2^256 := by
  have hs := sum_le_sum (s := univ) (fun a _ => rise a)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,fintype_card_digest,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ (f L)] at hs
  rw [add_mul]
  exact le_of_add_le_add_right ((hs.trans (add_le_add le_rfl cost)).trans
    (by rw [add_comm (∑ a, prior a),← add_assoc]))

end
end Packed674.Wire

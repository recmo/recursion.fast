import PackedMaskPrice

namespace Packed674.Machine
open RecursionFast RecursionFast.PaperTheorem Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
noncomputable section

local notation "N" => ((2 : ℝ≥0)^256)

-- The rate can depend on the revealed domain. Its conditional mean is
-- unchanged by a fresh query, even when the next query is adaptive.
theorem variable_bound {α : Type} (μ rate : Log → ℝ≥0) (B : α → Log → Prop)
    (step : ∀ L q, L.length < logCap → μ L < 1 → q ∉ L.map Prod.fst →
      ∑ a : Digest, μ (L ++ [(q,a)]) ≤ (μ L + rate L) * N)
    (avg : ∀ L q, q ∉ L.map Prod.fst → N⁻¹ * ∑ a : Digest, rate (L ++ [(q,a)]) = rate L)
    (final : ∀ x L, B x L → L.length ≤ logCap → 1 ≤ μ L) :
    ∀ (p : OProg α) (n : ℕ) (L : Log), (∀ H, Consistent H L → (p.queries H).length ≤ n) →
      L.length + n ≤ logCap → prob B p L ≤ μ L + n * rate L
  | .ret x, n, L, _, hlen => ind_le fun hb => (final x L hb (by omega)).trans le_self_add
  | .query q c, 0, L, h, _ => (bound_zero h).elim
  | .query q c, n+1, L, h, hlen => by
    by_cases small : μ L < 1
    · simp only [prob]
      cases hf : L.find? (fun e => decide (e.1 = q)) with
      | some e =>
        exact (variable_bound μ rate B step avg final _ _ _ (bound_found hf h) (by omega)).trans
          (by gcongr; omega)
      | none =>
        have fresh := find_none_fresh hf
        apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          variable_bound μ rate B step avg final _ n _ (bound_fresh hf h a) (by simp; omega)) zero_le)
        rw [Finset.sum_add_distrib,← Finset.mul_sum,mul_add,mul_left_comm _ (n:ℝ≥0),avg L q fresh]
        apply (add_le_add (mul_le_mul_of_nonneg_left (step L q (by omega) small fresh) zero_le) le_rfl).trans
        rw [mul_comm _ N,inv_mul_cancel_left₀ (by positivity)]
        push_cast
        exact le_of_eq (by ring)
    · exact (prob_le_one B _ _).trans ((le_of_not_gt small).trans le_self_add)

def jointRate (L : Log) : ℝ≥0 := maskRate L + (fullBadCount : ℝ≥0) / 2^256

theorem joint_average (L : Log) (q : ByteArray) (h : q ∉ L.map Prod.fst) :
    N⁻¹ * ∑ a : Digest, jointRate (L ++ [(q,a)]) = jointRate L := by
  unfold jointRate
  rw [Finset.sum_add_distrib,mul_add,mask_martingale L q h,avg_const]

structure MaskLaw (f : Log → ℝ≥0) : Prop where
  empty : f [] = 0
  step : ∀ L q, L.length < logCap → ¬ FullBad L → f L < 1 → q ∉ L.map Prod.fst →
    ∑ a : Digest, clean f (L ++ [(q,a)]) ≤
      (f L + if Quiet L q then maskRate L else 0) * 2^256

open Multiproof.TruncatedMerkle (satisfying)
theorem mask_step {f : Log → ℝ≥0} (law : MaskLaw f) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (h : joint f L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, joint f (L ++ [(q,a)]) ≤
      (joint f L + jointRate L) * 2^256 := by
  obtain ⟨hf,ht,_⟩ := joint_small h
  have hb : (∑ a : Digest, if FullBad (L ++ [(q,a)]) then (1 : ℝ≥0) else 0) ≤
      (fullBadCount : ℝ≥0) := by
    rw [Finset.sum_boole]
    exact_mod_cast full_bad_step_frac hf hq hl
  have hi : ∑ a : Digest, clean sumT4Opt (L ++ [(q,a)]) ≤
      (sumT4Opt L + if Quiet L q then 0 else maskRate L) * 2^256 := by
    split
    · next hu =>
      rw [add_zero]
      calc
        _ ≤ ∑ _ : Digest, sumT4Opt L := by
          refine Finset.sum_le_sum fun a _ => ?_
          unfold clean
          split
          · exact zero_le
          next ha => exact sumT4Opt_le_of_no_new hf ha hq (hu a)
        _ = _ := by
          rw [Finset.sum_const,Finset.card_univ,fintype_card_digest,nsmul_eq_mul,
            Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    · exact (sumT4Opt_step L q hf hq).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mask_min L)) zero_le)
  have eq : ∀ M, joint f M = (if FullBad M then 1 else 0) + clean f M + clean sumT4Opt M := by
    intro M; unfold joint clean; split <;> simp
  simp_rw [eq (L ++ _)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine (add_le_add (add_le_add hb (law.step L q hl hf ht hq)) hi).trans ?_
  simp only [jointRate,joint,ite_eq_right hf,add_mul,div_mul_cancel₀ _ (by norm_num : (2 : ℝ≥0)^256 ≠ 0)]
  split <;> exact le_of_eq (by ring)


end
end Packed674.Machine

import OpeningTrace76Budget
namespace Packed674.Opening76Domain
open RecursionFast RecursionFast.PaperTheorem Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open CombinedCert Lvm.Nb Finset
open Machine (clean Quiet withDomain quiet_first joint_small variable_bound LoadBudget joint_arithmetic joint_release_arithmetic)
open Opening76Bank Opening76Ledger
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
local notation "N" => ((2 : ℝ≥0)^256)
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
    (hl : L.length < logCap) (h : Machine.joint f L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, Machine.joint f (L ++ [(q,a)]) ≤
      (Machine.joint f L + jointRate L) * 2^256 := by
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
  have eq : ∀ M, Machine.joint f M = (if FullBad M then 1 else 0) + clean f M + clean sumT4Opt M := by
    intro M; unfold Machine.joint clean; split <;> simp
  simp_rw [eq (L ++ _)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine (add_le_add (add_le_add hb (law.step L q hl hf ht hq)) hi).trans ?_
  simp only [jointRate,Machine.joint,ite_eq_right hf,add_mul,div_mul_cancel₀ _ (by norm_num : (2 : ℝ≥0)^256 ≠ 0)]
  split <;> exact le_of_eq (by ring)

theorem packed_rate : (2 : ℝ≥0)⁻¹ ^ 140 + jointRate [] ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  unfold jointRate
  apply (add_le_add le_rfl (add_le_add mask_initial le_rfl)).trans
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [fullBadCount, logCap]

theorem variable_ks {off : Log → Prop} (load : LoadBudget off) {f : Log → ℝ≥0} (law : MaskLaw f)
    {R : Digest → Wit → Prop} {V' : Digest → Proof → OProg Bool}
    {E' : Digest → Proof → Log → Option Wit} {qV : ℕ}
    (hqV : ∀ H c π, ((V' c π).queries H).length ≤ qV)
    (hfinal : ∀ L c π, L.length ≤ logCap → ¬ off L → Machine.joint f L < 1 →
      (V' c π).runLog L = some true → ∃ w, E' c π L = some w ∧ R c w) :
    KS R V' E' ((2 : ℝ≥0)⁻¹ ^ 128) qV := by
  refine ⟨hqV, fun A Q hA hQ => ?_⟩
  set G : OProg (Digest × Proof) := A.bind fun x => (V' x.1 x.2).bind fun _ => .ret x
  set n := Q + qV
  have hG : ∀ H, (G.queries H).length ≤ n := fun H => by
    rw [OProg.queries_bind, OProg.queries_bind, List.length_append, List.length_append]
    simp only [OProg.queries, List.length_nil, add_zero]
    exact Nat.add_le_add (hA H) (hqV H _ _)
  let Win : (Digest × Proof) → Log → Prop := fun x L =>
    (V' x.1 x.2).runLog L = some true ∧ ¬ ∃ w, E' x.1 x.2 L = some w ∧ R x.1 w
  have hsplit : prob Win G [] ≤ prob (fun _ L => off L) G [] +
      prob (fun x L => ¬ off L ∧ Win x L) G [] := by
    refine (prob_mono (fun x L hw => ?_) G []).trans (prob_or_le _ _ G [])
    by_cases ho : off L
    · exact Or.inl ho
    · exact Or.inr ⟨ho, hw⟩
  have h1 : prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 140 :=
    load G n hG hQ
  have h2 := variable_bound (Machine.joint f) jointRate (fun x L => ¬ off L ∧ Win x L)
    (mask_step law) joint_average
    (fun x L ⟨hno,hacc,hext⟩ hlen => not_lt.mp fun hlt => hext (hfinal L x.1 x.2 hlen hno hlt hacc))
    G n [] (fun H _ => hG H) (by simpa using hQ)
  rw [show Machine.joint f [] = 0 by simp [Machine.joint,not_fullBad_nil,law.empty,sumT4Opt_nil],zero_add] at h2
  apply (hsplit.trans (add_le_add h1 h2)).trans
  rw [← mul_add]
  simpa only [n,Nat.cast_add] using mul_le_mul_of_nonneg_left packed_rate (zero_le : (0:ℝ≥0) ≤ n)


end
end Packed674.Opening76Domain

import PackedChain
import PackedRisk
import PackedIndex
import Batteries.Tactic.OpenPrivate

open private Lvm6.UnifiedPot.isNode4_parent_of_ne_seed from Lvm6UnifiedPot

namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000
set_option exponentiation.threshold 1024

-- Pay the initial risk only once, on the very first query. Subsequent
-- domain reveals are martingale steps, including adaptive selections.
def withDomain (risk f : Log → ℝ≥0) (L : Log) : ℝ≥0 :=
  f L + if L = [] then 0 else risk L

theorem quiet_first (q : ByteArray) : Quiet [] q := by
  intro a I h
  rcases Lvm6.UnifiedPot.isNode4_parent_of_ne_seed h with ⟨i,hi,_⟩ | ⟨i,hi,_⟩ <;> cases hi

theorem initial_fits : risk [] ≤ ε4_nn := by
  refine risk_initial.trans ?_
  rw [← NNReal.coe_le_coe]
  unfold ε4_nn
  norm_num [Inner4Ary.epsIBNum4_120]

structure RemainingLaw (risk f : Log → ℝ≥0) : Prop where
  empty : f [] = 0
  first : ∀ q, ∑ a : Digest, clean f [(q,a)] ≤ (ε4_nn - risk []) * 2^256
  step : ∀ L q, L ≠ [] → L.length < logCap → ¬ FullBad L → f L + risk L < 1 →
    q ∉ L.map Prod.fst →
    ∑ a : Digest, clean f (L ++ [(q,a)]) ≤
      (f L + if Quiet L q then ε4_nn else 0) * 2^256

theorem domain_law_aux (risk : Log → ℝ≥0) (initial_fits : risk [] ≤ ε4_nn)
    (risk_step : ∀ L q, q ∉ L.map Prod.fst → (2^256 : ℝ≥0)⁻¹ * ∑ d : Digest, risk (L ++ [(q,d)]) = risk L)
    {f : Log → ℝ≥0} (h : RemainingLaw risk f) : TerminalLaw (withDomain risk f) where
  empty := by simp [withDomain,h.empty]
  step := by
    intro L q hl hb hs hf
    have hr : ∑ d : Digest, risk (L ++ [(q,d)]) = risk L * 2^256 := by
      rw [← risk_step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    apply le_trans (b := ∑ d : Digest, (clean f (L ++ [(q,d)]) + risk (L ++ [(q,d)])))
    · apply Finset.sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [withDomain]
    rw [Finset.sum_add_distrib,hr]
    by_cases hn : L = []
    · subst L
      simp only [List.nil_append,withDomain,h.empty,ite_true,quiet_first,zero_add]
      exact (add_le_add (h.first q) (le_refl _)).trans (by rw [← add_mul,tsub_add_cancel_of_le initial_fits])
    · unfold withDomain at hs ⊢
      rw [ite_eq_right hn] at hs ⊢
      have hbnd := h.step L q hn hl hb
      specialize hbnd hs hf
      apply le_trans (add_le_add hbnd (le_refl (risk L * 2^256)))
      rw [← add_mul,add_right_comm]

theorem domain_law {f : Log → ℝ≥0} (h : RemainingLaw risk f) : TerminalLaw (withDomain risk f) :=
  domain_law_aux risk initial_fits risk_step h

theorem certificate_with_domain (loadRows : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (loadRows i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (loadRows i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (loadRows 0) + sizeIR (loadRows 1) + sizeIR (loadRows 2) + sizeIR finish ≤ 753292)
    (hc : ∀ t, cost (loadRows 0) t + cost (loadRows 1) t + cost (loadRows 2) t + cost finish t ≤
      272981392768776 + 309*t)
    (pot : Digest → Log → ℝ≥0) (law : ∀ vk, RemainingLaw risk (pot vk))
    (extract : ∀ vk, TerminalExtraction (indexed loadRows finish) (withDomain risk (pot vk)) vk) :
    CertificateR XB.declared6B (candidate (indexed loadRows finish)) := by
  exact certificate_of_indexed loadRows finish hi hf ho hout hz hc
    (fun vk => withDomain risk (pot vk)) (fun vk => domain_law (law vk)) extract

end
end Packed674.Machine

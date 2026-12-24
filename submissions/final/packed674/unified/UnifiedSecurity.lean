import UnifiedLogSound
import UnifiedTerminalLaw

namespace Packed674.Unified
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm.Nb Lvm6.UnifiedPot
open Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
set_option autoImplicit false
set_option maxRecDepth 9000

theorem recursive_complete (S : Submission) (hV : S.V = Vwith dispatch) (hq : S.qV = qVlvm)
    (hP : S.P = fun _ _ w => .ret (WitnessSending.encodeF w)) (vk : Digest) :
    CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) 0 :=
  Lvm.T.complete dispatch S hV hq hP vk

theorem query_bound (vk : Digest) (H : ByteArray → Digest) (c : Digest) (π : Proof) :
    ((Vwith dispatch vk c π).queries H).length ≤ qVlvm := by
  refine V_queries_le dispatch H ?_ vk c π
  intro k d p hs
  unfold dispatch
  split
  · exact (queries k d p H).trans (by decide)
  unfold JointInner.dispatch
  split
  · exact (JointInner.cost H k d p).trans (by decide)
  · have h := Packed674.queries H k d p
    rw [Packed674.verifier, VTw.VwithS_eq, VTw.VwithT_eq, V_S succinct k d p hs] at h
    exact h

/-- Only witness-sending and the pre-existing proof formats remain to be
    supplied by the fallback. The unified branch uses the actual query log. -/
theorem security_of_fallback (S : Submission) (hv : S.V = Vwith dispatch) (hq : S.qV = qVlvm)
    (terminal : XIR) (legacy : Digest → Proof → Log → Option Wit) (vk : Digest)
    {off : Log → Prop} (load : LoadBudget off) {f : Log → ℝ≥0}
    (law : MaskLaw (FiatShamir.combined f))
    (fallback : ∀ L c π, L.length ≤ logCap → ¬ off L → ¬ FullBad L →
      f L < 1 → μI_inner4 L < 1 → ¬ (isS π = true ∧ tag π = true) →
      (S.V vk c π).runLog L = some true →
      ∃ w, Machine.E terminal (Machine.outside legacy) c π L = some w ∧ Rel (S.acc vk) c w) :
    KS (Rel (S.acc vk)) (S.V vk) (Machine.E terminal (Machine.outside legacy))
      ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine variable_ks load law (by rw [hv]; exact query_bound vk) ?_
  intro L c π hl ho small ok
  obtain ⟨clean,both,inner⟩ := joint_small small
  unfold FiatShamir.combined at both
  by_cases h : isS π = true ∧ tag π = true
  · exact FiatShamir.extract_log S hv hq terminal legacy vk c π L h.1 h.2 clean
      (lt_of_le_of_lt le_add_self both) ok
  exact fallback L c π hl ho clean (lt_of_le_of_lt le_self_add both) inner h ok

end Packed674.Unified

import UnifiedClaimBridge
import PackedBundle0266

namespace Packed674.Unified.Terminal.Wire
open Lvm6 Lvm6.Ty
open Lvm6.PhB (wireSumQ2B)
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gGamma gWire)
open Finset
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q : Program) (lay : Lay) (zq : β → ℕ → FK) (R : β → Prop)

def End (γ : E2) (rx ry : List E2) (e : E2) (q : β) : Prop :=
  e = wireGE Q lay (zq q) γ rx ry

noncomputable def wireSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (h0 : lay.Ok Q)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax) (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax) (hT : T ≤ εmax)
    (rx v : List E2) :
    Spec (wireSumQ2B v)
      (fun h ↦ rx.length = xVars ∧ v.length = 3 ∧ Doomed C (fun q ↦ v = vals3 Q lay (zq q) rx ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars ∧
        Doomed C (fun q ↦ End Q lay zq w.1 rx w.2.1.1 w.2.1.2 q ∧ R q) h) εmax 0 T := by
  exact if hz : rx.length = xVars ∧ v.length = 3 then by
    unfold wireSumQ2B
    refine ((doomE2SampleSpec (T := 0) hst hcard (fun q ↦ v = vals3 Q lay (zq q) rx ∧ R q)
      (fun γ q ↦ Ty.wBatchE γ v =
        tCubeSumF yVars (wireGE Q lay (zq q) γ rx) [] ∧ R q)
      (errG gGamma 2) (fun q hq ↦ by
        by_cases hR : R q
        · have hne : v ≠ vals3 Q lay (zq q) rx := fun h ↦ hq ⟨h, hR⟩
          refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans
            (Ty.gamma_escapeE (by norm_num) hz.2 (by simp [vals3]) hne)
          rw [h.2.1, wire_nilE Q lay h0 _ _ hz.1]
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hγ).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
    refine (sumcheckGSpec (T := 0) hst hcard R
      (Fm := fun q acc ↦ tCubeSumF yVars (wireGE Q lay (zq q) γ rx) acc)
      (tCubeSumF_plainFamily yVars 2 _ fun q pre post ↦ polyLEF_wireGE Q lay (zq q) γ rx pre post)
      (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw yVars [] _ (by simp)).bind'
      fun rf ↦ ?_
    exact if hry : rf.1.length = yVars then
      ((e2ReadSpec hst (fun q ↦ rf.2 = tCubeSumF yVars
          (wireGE Q lay (zq q) γ rx) ([] ++ rf.1) ∧ R q)
          hT).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun wEval ↦
      (Spec.ret (Post := fun w h ↦ w.2.1.1.length = yVars ∧
          Doomed C (fun q ↦ End Q lay zq w.1 rx w.2.1.1 w.2.1.2 q ∧ R q) h) (γ, rf, wEval)).mono
        (fun _ hp ↦ ⟨hry, Doomed.mono hp fun q ⟨hE, hR⟩ ↦
          ⟨by rw [List.nil_append, tCubeSumF_full _ _ hry]; exact hE, hR⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Packed674.Unified.Terminal.Wire

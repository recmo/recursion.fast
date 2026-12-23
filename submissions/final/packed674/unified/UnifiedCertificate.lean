import UnifiedFallback
import PackedBundle0363

namespace Packed674.Unified
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Inner4Ary.XDesc
open Packed674.Machine Lvm.Bip
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def machineExtract (terminal : XIR) := Machine.E terminal (Machine.outside (legacy terminal))

def submission (terminal : XIR) : Submission :=
  { XB.submissionOfB dispatch (machineExtract terminal) (Machine.machine terminal) with
    V := VTw.VwithS dispatch }

theorem submission_eq (terminal : XIR) :
    submission terminal = XB.submissionOfB dispatch (machineExtract terminal) (Machine.machine terminal) := by
  simp only [submission,VTw.VwithS_eq,VTw.VwithT_eq]
  rfl

/-- All obligations except terminal recovery and its static bounds are
    discharged here, including extraction outside the machine domain. -/
theorem certificate (terminal : XIR) (ok : TerminalOk terminal)
    (size : sizeIR terminal ≤ 487841)
    (finish : ∀ vk, Finish (fun L => BadOff L ∨ Packed674.Late.Bad L) terminal
      (jointPotential Binding.extra (bindingCost Binding.retro)) vk) :
    CertificateR XB.declared6B (submission terminal) := by
  rw [submission_eq]
  have hc := Machine.computes terminal ok (Machine.outside (legacy terminal))
  have hsz := Machine.program_size terminal size
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · have hεEq : (XB.submissionOfB dispatch (machineExtract terminal) (Machine.machine terminal)).ε =
        (2 : ℝ≥0)⁻¹ ^ 128 :=
      submissionOf_ε dispatch (machineExtract terminal) (Machine.machine terminal)
    rw [hεEq]
    exact sound (XB.submissionOfB dispatch (machineExtract terminal) (Machine.machine terminal)) rfl rfl
      (load_budget Binding.small) terminal vk
      (unifiedLaw Binding.extra Binding.retro_law) (finish vk)
  · rw [show (XB.submissionOfB dispatch (machineExtract terminal) (Machine.machine terminal)).δ = 0 from submissionOf_δ dispatch (machineExtract terminal) (Machine.machine terminal)]
    exact complete dispatch _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB dispatch (machineExtract terminal) (Machine.machine terminal)).ε = (2 : ℝ≥0)⁻¹ ^ 128 from
        submissionOf_ε dispatch (machineExtract terminal) (Machine.machine terminal)]; rfl,
      by rw [show (XB.submissionOfB dispatch (machineExtract terminal) (Machine.machine terminal)).δ = 0 from
        submissionOf_δ dispatch (machineExtract terminal) (Machine.machine terminal)]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

end Packed674.Unified

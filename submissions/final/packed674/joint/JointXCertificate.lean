import JointXSecurity
import JointEntry

/- A joint-aware verifier and extractor parameterized by the terminal
   decoder. The terminal witness may use both projections of one packet. -/
namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Inner4Ary.XDesc
open Packed674.Machine
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def submission (terminal : XIR) : Submission :=
  { XB.submissionOfB dispatch (E terminal) (machine terminal) with
    V := VTw.VwithS fastDispatch }

theorem submission_eq (terminal : XIR) :
    submission terminal = XB.submissionOfB dispatch (E terminal) (machine terminal) := by
  simp only [submission,fast_eq,VTw.VwithS_eq,VTw.VwithT_eq]
  rfl

theorem certificate (terminal : XIR) (ok : TerminalOk terminal)
    (size : sizeIR terminal ≤ 610000)
    (secure : ∀ vk, KS (Rel (accV dispatch vk)) (Vwith dispatch vk)
      (E terminal) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm) :
    CertificateR XB.declared6B (submission terminal) := by
  rw [submission_eq]
  have hc := computes terminal ok
  have hsz := program_size terminal size
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · have haccEq : (XB.submissionOfB dispatch (E terminal) (machine terminal)).acc = accV dispatch :=
      acc_eq dispatch _ rfl rfl
    have hεEq : (XB.submissionOfB dispatch (E terminal) (machine terminal)).ε = (2 : ℝ≥0)⁻¹ ^ 128 :=
      submissionOf_ε dispatch (E terminal) (machine terminal)
    rw [haccEq, hεEq]
    exact secure vk
  · rw [show (XB.submissionOfB dispatch (E terminal) (machine terminal)).δ = 0 from submissionOf_δ dispatch (E terminal) (machine terminal)]
    exact complete dispatch _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB dispatch (E terminal) (machine terminal)).ε = (2 : ℝ≥0)⁻¹ ^ 128 from
        submissionOf_ε dispatch (E terminal) (machine terminal)]; rfl,
      by rw [show (XB.submissionOfB dispatch (E terminal) (machine terminal)).δ = 0 from
        submissionOf_δ dispatch (E terminal) (machine terminal)]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

end Packed674.JointInner.View

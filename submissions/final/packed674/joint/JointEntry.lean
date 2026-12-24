import JointSecurity
import JointLayout
import JointCheck

namespace Packed674.JointInner
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Packed674.Machine
open scoped NNReal
set_option autoImplicit false

def fastDispatch : SProg := fun vk c π =>
  if tag π then optimized vk c π else succinct vk c π

theorem fast_eq : fastDispatch = dispatch := by
  unfold fastDispatch dispatch
  rw [optimized_eq]

/-- An interface for the missing machine implementation. No default
    extractor program is supplied for joint packets. -/
noncomputable def entry (ext : XProg) : Submission :=
  XB.submissionOfB fastDispatch (combinedE packedProgram) ext

theorem entry_secure (ext : XProg) (vk : Digest) :
    KS (Rel ((entry ext).acc vk)) ((entry ext).V vk) (entry ext).E (entry ext).ε (entry ext).qV := by
  unfold entry
  rw [fast_eq, acc_eq dispatch _ rfl rfl]
  rw [show (XB.submissionOfB dispatch (combinedE packedProgram) ext).ε = (2 : ℝ≥0)⁻¹ ^ 128 from
    submissionOf_ε dispatch (combinedE packedProgram) ext]
  exact recursive_secure vk

theorem entry_complete (ext : XProg) (vk : Digest) :
    CompleteWithError (Rel ((entry ext).acc vk)) ((entry ext).P vk) ((entry ext).V vk) (entry ext).δ := by
  unfold entry
  rw [fast_eq, show (XB.submissionOfB dispatch (combinedE packedProgram) ext).δ = 0 from
    submissionOf_δ dispatch (combinedE packedProgram) ext]
  exact recursive_complete _ rfl rfl rfl vk

theorem certificate_of_machine (ext : XProg)
    (hc : Computes ext (combinedE packedProgram) XB.fuel6B) (hsz : ext.body.size ≤ progCap) :
    CertificateR XB.declared6B (entry ext) := by
  refine ⟨⟨entry_secure ext, entry_complete ext, hc, ?_⟩, ?_⟩
  · unfold entry
    refine ⟨by rw [show (XB.submissionOfB fastDispatch (combinedE packedProgram) ext).ε =
        (2 : ℝ≥0)⁻¹ ^ 128 from submissionOf_ε fastDispatch (combinedE packedProgram) ext]; rfl,
      by rw [show (XB.submissionOfB fastDispatch (combinedE packedProgram) ext).δ = 0 from
        submissionOf_δ fastDispatch (combinedE packedProgram) ext]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · unfold entry
    refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

end Packed674.JointInner

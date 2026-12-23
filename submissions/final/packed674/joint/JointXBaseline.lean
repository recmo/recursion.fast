import JointXCertificate

/- End-to-end certificate regression for the joint extension paired with the
   existing packed terminal. This provides a checked reference for replacing
   the terminal with one whose node relation uses the two joint projections. -/
namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Inner4Ary.XDesc
open Packed674.Machine
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

theorem packed_size : sizeIR packedProgram ≤ 610000 := by decide +kernel

theorem old_finish {off : Log → Prop} {terminal : XIR} {f : Log → ℝ≥0} {vk : Digest}
    (h : MaskExtraction off terminal f vk) : Finish off terminal f vk := by
  intro L c π cap clear good small hs hb flag guard ok
  obtain ⟨w,rel,decode⟩ := h L c π cap clear good small hs hb flag guard ok
  exact ⟨w,lift_rel rel,decode⟩

theorem baseline_certified : CertificateR XB.declared6B (submission packedProgram) :=
  certificate _ packed_resources.1 packed_size fun vk =>
    sound (load_budget Binding.small) _ vk
      (jointLaw Binding.extra Binding.retro Binding.retro_law)
      (old_finish (jointExtract vk Binding.extra Packed674.Late.Bad (bindingCost Binding.retro)
        (Binding.opening vk)))

end Packed674.JointInner.View

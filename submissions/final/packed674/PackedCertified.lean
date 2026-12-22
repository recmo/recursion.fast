import PackedJointExtract
import PackedJointChargeLaw
import PackedOpeningLaw

namespace Packed674.Machine
open RecursionFast Lvm6 Lvm6.CombinedCert

/-- The three packed commitments share a single log and a single error budget. -/
theorem packedCertificate : CertificateR XB.declared6B (candidate packedProgram) :=
  jointCertificate Binding.extra Packed674.Late.Bad (bindingCost Binding.retro)
    Binding.small (jointLaw Binding.extra Binding.retro Binding.retro_law) Binding.opening

end Packed674.Machine

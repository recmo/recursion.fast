import CombinedBudget

namespace Packed674
open RecursionFast Lvm.X Lvm6 Lvm6.CombinedCert Lvm6.Inner4Ary.XDesc

-- Keep the compiled decoders abstract while deriving the size formula.
theorem sizeBudget (terminal inner : XIR) (ht : sizeIR terminal ≤ 793000)
    (hi : sizeIR inner ≤ 255000) :
    (toProg XB.mem6B mpwX (extIRFinal terminal inner)).body.size ≤ progCap := by
  have hp := sizeIR_parseFinalIR
  have hw := sizeIR_wIR
  have hinit : blkSteps initPs.length ≤ 10 := by decide
  have hblk : blkSteps ([] : List Prim).length ≤ 10 := by decide
  simp only [toProg, size_compile, extIRFinal, sizeIR, progCap]
  omega

theorem sizeWithInner (terminal : XIR) (ht : sizeIR terminal ≤ 793000) :
    (toProg XB.mem6B mpwX (extIRFinal terminal decInner4)).body.size ≤ progCap :=
  sizeBudget terminal decInner4 ht sizeIR_decInner4_le

theorem baseSize : extXFinal.body.size ≤ progCap :=
  sizeWithInner _ (sizeIR_decBC.trans (by decide))
end Packed674

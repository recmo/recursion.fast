import UnifiedFrontFast
import UnifiedPadOpt
import UnifiedContraction
import UnifiedInputOpt

namespace Packed674.Unified.Terminal.Grid
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Placement Lvm6.Ring
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

def adjustedOpt (top : Bool) (c : KClaimF) := c.value - paddingOpt top c

def bundleOpt (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2) : FrobBundleF32 :=
  let tK : Fin 32 → FE2 := fun k =>
    if k.1 = 0 then
      adjustedOpt false sp.1 + μ * adjustedOpt true sp.2 + (μ * μ) * o.wEval +
        ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
    else ts.getD (k.1 - 1) 0
  ⟨fun k =>
    let bot := physicalOpt inputOpt false sp.1 k
    let top := physicalOpt inputOpt true sp.2 k
    let a := invFrobFE2 k.1 μ
    let b := invFrobFE2 k.1 (μ * μ)
    ⟨fun pt => bot pt + a * top pt + b * planeOpt o.ry k pt, tK k⟩⟩

theorem bundleOpt_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2) :
    bundleOpt sp o μ ts = bundleF sp o μ ts := by
  simp only [bundleOpt, bundleF, adjustedOpt, adjusted, paddingOpt_eq,
    physicalOpt_eq inputOpt_eq, planeOpt_eq]

def endOpt (sp : KClaimF × KClaimF) (o : Wire.FastResult) : VF FrobBundleF32 :=
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.pure (bundleOpt sp o μ ts)

def fastOpt (ev ev0 ev1 : List FE2 → FE2) (x : Hdr) : VF FClaim :=
  VF.bind fSpongeBodyB fun sp =>
  VF.bind (Wire.fast ev) fun o =>
  VF.bind (fAccProgBoth ev0 ev1 (x.accIn.1.map FE2.ofE2, FE2.ofE2 x.accIn.2)) fun _ =>
  VF.bind (endOpt sp o) fun fb =>
  fRingPhaseB P17B fb [scalarOpt x o]

theorem fastOpt_eq (ev ev0 ev1 : List FE2 → FE2) (x : Hdr) :
    fastOpt ev ev0 ev1 x = fast ev ev0 ev1 x := by
  simp only [fastOpt, fast, endOpt, endF, bundleOpt_eq, scalarOpt_eq]

end Packed674.Unified.Terminal.Grid

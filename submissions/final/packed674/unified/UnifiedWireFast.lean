import UnifiedGridSpec
import TerminalMatrix
import Lvm6VTwBTy

namespace Packed674.Unified.Terminal.Wire
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Parameters LeanVM.Protocol.Compile
set_option autoImplicit false
set_option maxHeartbeats 650000

structure FastResult where
  ry : List FE2
  wEval : FE2
  coeff : FE2
  value : FE2

def FastResult.decode (r : FastResult) : Result :=
  ⟨⟨r.ry.map FE2.toE2, r.wEval.toE2⟩, r.coeff.toE2, r.value.toE2⟩

def fast (ev : List FE2 → FE2) : VF FastResult :=
  VF.bind fZero fun z =>
  VF.bind (fWireSumQ2B z.2) fun w =>
  VF.pure ⟨w.2.1.1, w.2.2, phiG4F ev w.1 (z.1 ++ w.2.1.1), w.2.1.2⟩

theorem twin {ly : Lay} {ev : List FE2 → FE2} (ok : PhiOk ev program ly) :
    TwinF FastResult.decode (phase ly) (fast ev) := by
  unfold phase fast
  refine tw_bind tw_zero fun z => ?_
  refine twP_bind (tw_wireSumQ2B z.2 _ rfl) fun w _ => ?_
  refine tw_pure ?_
  simp only [FastResult.decode, woD, scD, l2D, toE2_phiG4F ok, List.map_append]
  rw [← PhB.wireMES_single_eq_phiG4E]
  rfl

end Packed674.Unified.Terminal.Wire

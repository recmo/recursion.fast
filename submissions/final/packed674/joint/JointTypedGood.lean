import JointCircuitGood
import Lvm6NodeBThm

namespace Packed674.JointInner.Circuit
open LeanVM.Parameters Lvm6 Lvm6.Ty Lvm6.Tower32
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Ty2 Lvm6.NodeB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

/-- Agreement between the typed verifier's relocation and the circuit's
    signature and trace projection, at every virtual address. -/
theorem typed_view (q32 : Stack) : NodeB.Typed.view q32 = view q32 := rfl

/-- The two typed wiring relations and the single accumulator check come
    directly from the 21-bit stack checked by the typed sumchecks. -/
theorem good_of_typed {x : Hdr} {q32 : Stack}
    (hB0 : PhB.RegBoundsOkB 0 tiPure4) (hB1 : PhB.RegBoundsOkB 1 tiLeaf4Copy1)
    (sp : Sponge (unpackStack32 q32))
    (ok : PhB.TStackB tiPure4 tiLeaf4Copy1 (PhB.pwAOf tiPure4 x)
      (PhB.pwBOf tiLeaf4Copy1 x) x.accIn q32) : Good x q32 := by
  obtain ⟨⟨h0,h1⟩,phi⟩ := ok
  refine ⟨sp, ?_, ?_, phi⟩
  · unfold PhB.zzB at h0
    simp only [↓reduceIte] at h0
    rwa [zViewOf4_viewB_col hB0, typed_view] at h0
  · unfold PhB.zzB at h1
    simp only [Nat.one_ne_zero, ↓reduceIte] at h1
    rwa [zViewOf4_viewB_col hB1, typed_view] at h1

end Packed674.JointInner.Circuit

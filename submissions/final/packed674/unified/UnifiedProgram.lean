import UnifiedBatch
import UnifiedPhases

open LeanVM.Protocol.Compile hiding Proof Bytes Word
namespace Packed674.Unified
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Lvm6.Inner4Ary.Whir4Ext (tree4Leaf sponge4Pure typed4Pure z2Of4)
set_option autoImplicit false

abbrev Reduction := SliceClaim × List StackClaim6

def slices (t s : Reduction) := [extendSlice true t.1, extendSlice false s.1]

def claims (c0 : List StackClaim6) (t s : Reduction) (ty : List StackClaim6) :=
  c0 ++ t.2.map (extendClaim 21 true) ++ (s.2 ++ ty).map (extendClaim 21 false)

/-- The high half contains the fresh data tree. The low half verifies
    the two signed children supplied in the checkpoint. -/
noncomputable def reductions (x y : Hdr4) (c0 : List StackClaim6) : VerifierProgram Bool :=
  tree4Leaf y >>= fun t =>
  sponge4Pure true x >>= fun s =>
  typed4Pure true x >>= fun ty =>
  finish (slices t s) (claims c0 t s ty)

noncomputable def program (x y : Hdr4) : VerifierProgram Bool :=
  commit4 194 >>= reductions x y

end Packed674.Unified

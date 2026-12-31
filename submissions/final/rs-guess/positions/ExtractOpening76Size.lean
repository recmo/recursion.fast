import ExtractOpening76Prefix

namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000


theorem pre_size : sizeIR pre.code = 48719 := by
  change sizeIR code = 48719
  have tail : sizeIR suffix = 2918 := by decide +kernel
  have zero : sizeIR clearPad = 24 := by decide +kernel
  have count (b : Bool) : sizeIR (plan b).code =
      ((fields b).map recoveryCount).sum + 1 + sizeIR (patchShared 461) + 1 := by
    change sizeIR (.seq (recoverList (fields b).zipIdx) (patchShared 461)) = _
    rw [sizeIR,size_recoverList]
    change (List.map (recoveryCount ∘ Prod.fst) _).sum + _ + _ + _ = _
    rw [← List.map_map,List.zipIdx_map_fst]
  have main : sizeIR body = 45775 := by
    rw [body,sizeIR,sizeIR,count true,count false]
    decide +kernel
  rw [code,sizeIR,main,sizeIR,zero,tail]

end Packed674.Columns14.PublicPrefix

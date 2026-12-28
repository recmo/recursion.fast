import PrivateLayout
import MaskProduct

namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def allocated (b : Block) : List Nat :=
  ((List.range b.addr.size).filter (fun m => Algebra.rest m != 0)).map (b.addr.getD · 0)

def correct (b : Block) : Bool :=
  b.addr.size == 2^b.width && b.addr.getD 0 1 == 0 &&
  (List.range b.width).all (fun i => b.addr.getD (2^i) 0 == accStart+2*(b.offset+i))

def layout : Bool :=
  blocks.toList.map Block.width == widths &&
  blocks.toList.map Block.offset == [0,8,16,23,30,37] &&
  blocks.toList.all correct &&
  blocks.toList.flatMap allocated == (List.range 974).map (fun i => accStart+90+2*i)

-- A kernel array lookup walks a list. Traverse the address list once
-- instead of indexing it for every non-coordinate mask.
private def productsAt (b : Block) : List Nat :=
  (b.addr.toList.zipIdx.filter (fun p => Algebra.rest p.2 != 0)).map Prod.fst

private theorem allocated_eq (b : Block) : allocated b = productsAt b := by
  have h : b.addr.toList.zipIdx =
      (List.range b.addr.size).map (fun i => (b.addr.getD i 0, i)) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have lt : i < b.addr.size := by simpa using hi
    simp [List.getElem_zipIdx, Array.getD_eq_getD_getElem?, lt]
  unfold productsAt
  rw [h, List.filter_map, List.map_map]
  rfl

theorem layout_checked : layout = true := by
  unfold layout
  rw [show allocated = productsAt from funext allocated_eq]
  decide +kernel

end Packed674.Columns14.Internal

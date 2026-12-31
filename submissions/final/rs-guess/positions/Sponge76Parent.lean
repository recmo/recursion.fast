import Sponge76Tower
import Sponge76Windows

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section

variable (z : Idx → E2)

open Packed674.Shared.PrivateGrid

-- The old two child rows occur fourteen words later within each lane.
-- Reindex only when applying the existing node serialization lemmas.
def parentStack (i : Nat) := Bridge.unpack z (i-28)

def parentInput (l : Nat) := Packed674.Shared.PrivateGrid.message (parentStack z) 2501 l

theorem child_shift (i : Nat) :
    unpackStack32 (parentStack z) (Packed674.Shared.PrivateGrid.source i) =
      unpackStack32 (Bridge.unpack z) (2560*(125+i%4)+(2485+i/4)) := by
  unfold unpackStack32 parentStack Packed674.Shared.PrivateGrid.source yAddr states Placement.rows
  rw [show 2*((25*(6-1)+i%4)*2560+(2499+i/4))-28 =
    2*(2560*(125+i%4)+(2485+i/4)) by omega,
    show 2*((25*(6-1)+i%4)*2560+(2499+i/4))+1-28 =
    2*(2560*(125+i%4)+(2485+i/4))+1 by omega]

theorem child_word (i : Nat) (hi : i < 8) :
    children (parentStack z) i = K.lane (outWord z (i%4) (2485+i/4)) := by
  rw [children,Placement.Y,ite_eq_left (by omega : 2499+i/4 < 2560),outWord,stateWord,
    min_eq_left (by omega : 2485+i/4 ≤ 2559)]
  exact congrArg K.lane (child_shift z i)

def parentPad (c : KClaim E2) :=
  eqAtF c.point 2487 * ([1,2,3,6,520,1087].foldl (fun v j => v + c.weights.getD j 0) 0)

theorem parent_contribution (c : KClaim E2) :
    (∑ l ∈ range 25, weighted c l (if l < 17 then parentInput z l else 0)) =
      ∑ j ∈ range 1600, contribution (parentStack z) (fun j => c.weights.getD j 0) j := by
  rw [show 1600=(25:Nat)*64 by decide,sum_range_mulK]
  refine sum_congr rfl fun l hl => sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hl
  have g := mem_range.mp hj
  rw [contribution,bit_at _ (by omega),show (64*l+j)/64=l by omega,
    show (64*l+j)%64=j by omega,parent_at _ (by decide),ite_eq_left h,
    ite_eq_right (by decide : ¬ cont 2501 = true),zero_add]
  rfl

theorem parent_value (c : KClaim E2) :
    (∑ l ∈ range 25, if l < 17 then eqAtF c.point 2487 * weighted c l (parentInput z l) else 0) =
      parentBit z c + parentPad c := by
  have eq (l : Nat) : (if l < 17 then eqAtF c.point 2487 * weighted c l (parentInput z l) else 0) =
      eqAtF c.point 2487 * weighted c l (if l < 17 then parentInput z l else 0) := by
    split <;> simp [weighted_zero]
  simp_rw [eq]
  rw [← mul_sum,parent_contribution,show 1600=(520:Nat)+1080 by decide,sum_range_add,
    pad_sum,show 520=(8:Nat)+512 by decide,sum_range_add,tag_sum,body_sum]
  simp only [parentBit,parentPad,Packed674.Shared.PrivateGrid.laneSum,child_shift,bits64,List.foldl_cons,List.foldl_nil,zero_add]
  rw [← mul_add]
  have reorder (a b c d : E2) : a+b+(c+d) = b+(a+c+d) := by ac_rfl
  exact congrArg (eqAtF c.point 2487 * ·) (reorder _ _ _ _)

end
end Trial.Entry.Capture.Sponge

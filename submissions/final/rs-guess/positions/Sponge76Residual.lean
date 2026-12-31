import Sponge76Layers
import Sponge76Pad
import Sponge76Parent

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

open LeanVM.Protocol.KeccakGkr (inState)

def msgWord (i l : Nat) :=
  messageData z l i + region 2037 1 (fun _ => traceLane l) i +
    region 2487 1 (fun _ => parentInput z l) i

def inputWord (i l : Nat) := previousWord z l i + if l < 17 then msgWord z i l else 0

def spongeColumn := inputCol z (inputWord z)

theorem read_one (c : KClaim E2) (l a : Nat) (x : K) (h : a < 3712) :
    readInputs c l (region a 1 (fun _ => x)) = eqAtF c.point a * weighted c l x := by
  rw [read_region _ _ _ _ _ h,sum_range_one,Nat.add_zero]

theorem inputs_value (c : KClaim E2) (l : Nat) :
    inputsValue (inputWord z) c l =
      auxiliary z c l +
      (if l < 17 then eqAtF c.point 2037 * weighted c l (traceLane l) else 0) +
      (if l < 17 then eqAtF c.point 2487 * weighted c l (parentInput z l) else 0) := by
  change readInputs c l (fun i => inputWord z i l) = _
  by_cases hl : l < 17
  · simp only [inputWord,hl,↓reduceIte,msgWord,read_add,read_one _ _ 2037 _ (by decide),
      read_one _ _ 2487 _ (by decide),auxiliary,add_assoc]
  · simp only [inputWord,hl,↓reduceIte,add_zero,auxiliary]

theorem padding_eq (c : KClaimF) :
    (Capture.padding c).toE2 = parentPad c.dec + tracePad c.dec := by
  simp only [Capture.padding,parentPad,tracePad,KClaimF.dec,List.foldl_cons,List.foldl_nil,
    toE2_add',toE2_mul',toE2_arr_getD,eqAtFB_eq,toE2_eqAtF,toE2_zero']

def bottomActual (c : KClaim E2) :=
  claimSumB (statesOfB (inState 12 (spongeColumn z)) 4) 12 c.point c.weights

def topActual (c : KClaim E2) :=
  claimSumB (topStateOf 12 (spongeColumn z) (outWord z)) 12 c.point c.weights

theorem bottom_actual (c : KClaimF) :
    bottomActual z c.dec = evaluate (fun k => layerDecoded z c false k + parentDecoded z c k) +
      (Capture.padding c).toE2 := by
  rw [bottomActual,spongeColumn,bottom_eq,evaluate_add,layerBit_value,parentBit_eq,padding_eq]
  simp only [inputs_value,Bool.false_eq_true,↓reduceIte,← add_assoc]
  rw [sum_add_distrib,sum_add_distrib,trace_value,parent_value]
  have reorder (a b c d : E2) : a+b+(c+d) = a+c+d+b := by ac_rfl
  exact reorder _ _ _ _

theorem top_actual (c : KClaimF) :
    topActual z c.dec = evaluate (fun k => layerDecoded z c true k) := by
  rw [topActual,spongeColumn,top_eq,layerBit_value]
  simp only [↓reduceIte,add_zero]

def slices (b t : KClaimF) (mu : E2) (k : Fin 32) :=
  layerDecoded z b false k + parentDecoded z b k + invFrobE2 k.val mu * layerDecoded z t true k

theorem slices_value (b t : KClaimF) (mu : E2) :
    evaluate (slices z b t mu) + (Capture.padding b).toE2 =
      bottomActual z b.dec + mu * topActual z t.dec := by
  unfold slices
  rw [bottom_actual,top_actual,evaluate_add,evaluate_mul,add_right_comm]

theorem bottom_correct (c : KClaimF)
    (h : evaluate (fun k => layerDecoded z c false k + parentDecoded z c k) =
        c.value.toE2 + (Capture.padding c).toE2) :
    ClaimTrueB (statesOfB (inState 12 (spongeColumn z)) 4) 12 c.dec := by
  change c.value.toE2 = bottomActual z c.dec
  rw [bottom_actual,h,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem top_correct (c : KClaimF)
    (h : evaluate (fun k => layerDecoded z c true k) = c.value.toE2) :
    ClaimTrueB (topStateOf 12 (spongeColumn z) (outWord z)) 12 c.dec := by
  change c.value.toE2 = topActual z c.dec
  rw [top_actual,h]

end
end Trial.Entry.Capture.Sponge

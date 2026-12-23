import UnifiedSponge

namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (inState lane_inState sbit roundsFrom_zero)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Two views of the same stack. The bottom includes the absorbed inputs,
    and the top ends with the Keccak outputs. Neither is separately committed. -/
def endpoint (top : Bool) (q : Stack) (i : Nat) : K :=
  if top then unpackStack32 q ((i/4096)*rows + physical (i%4096))
  else column q i

theorem top_endpoint (q : Stack) {m x j : Nat} (hm : m < 6) (hx : x < 4096) (hj : j < 1600) :
    spStateOff 0 12 (endpoint true q) m x j = topStateOf 12 (column q) (output q) m x j := by
  rw [top_read q hm hx hj]
  unfold spStateOff
  simp only [endpoint, ↓reduceIte, zero_add, show (2:Nat)^12 = 4096 by decide,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (by decide : 0 < 4096),
    Nat.div_eq_of_lt hx, zero_add]

theorem bottom_endpoint (q : Stack) (m x j : Nat) (hj : j < 1600) :
    spStateOff 0 12 (endpoint false q) m x j = statesOfB (inState 12 (column q)) 4 m x j := by
  unfold spStateOff statesOfB segStateB
  rw [show 4-4 = (0:Nat) by decide, roundsFrom_zero, sbit, lane_inState 12 _ m x (by omega)]
  simp only [zero_add]
  rfl

theorem endpoint_sum (top : Bool) (q : Stack) (claim : KClaim E2) (hs : ClaimShapeB 12 claim) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ i : Fin (2 ^ 21), spFrobWtB 0 12 claim k (boolPt 21 i) * ofK2 (packStack32 (endpoint top q) i)) =
    claimSumB (if top then topStateOf 12 (column q) (output q) else statesOfB (inState 12 (column q)) 4)
      12 claim.point claim.weights := by
  rw [spFrobWtB_sum_off 0 12 (by decide) (by decide) _ claim hs (fun i _ => packStack32_mem_low _ i)]
  rw [show unpackStack32 (packStack32 (endpoint top q)) = endpoint top q from
    funext (unpack_packStack32 _)]
  refine claimSumB_congr 12 (fun m x j hm hx hj => ?_) _ _
  cases top
  · exact bottom_endpoint q m x j hj
  · exact top_endpoint q hm (by omega) hj

end Packed674.Unified.Terminal.Placement

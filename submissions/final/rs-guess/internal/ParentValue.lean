import PrivateBatch

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (inState lane_inState sbit roundsFrom_zero)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32 Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
noncomputable section

theorem same_state (s : Stack) (m x : Nat) (hx : x < 4096) (ne : m ≠ 0 ∨ x ≠ 2501) :
    inState 12 (parentColumn s) m x = inState 12 (Placement.column s) m x := by
  apply Vector.ext
  intro l hl
  simp only [inState,Vector.getElem_ofFn,show (2:Nat)^12 = 4096 by decide,
    column_at s hx,parent_at s hx,input]
  rcases ne with h|h
  · rw [ite_eq_right (show ¬ 25*m+l < 25 by omega),ite_eq_right (show ¬ 25*m+l < 25 by omega)]
  · simp only [message,ite_eq_right h]

theorem top_same (s : Stack) (c : KClaim E2) :
    claimSumB (topStateOf 12 (parentColumn s) (output s)) 12 c.point c.weights =
      spongeValue true c s := by
  unfold spongeValue
  refine claimSumB_congr 12 (fun m x j _ hx _ => ?_) _ _
  simp only [↓reduceIte,topStateOf,same_state s (m+1) x (by omega) (Or.inl (by omega))]

def rowValue (col : Nat → K) (c : KClaim E2) (z : Nat) :=
  eqAtF c.point z * ∑ j ∈ range 1600, c.weights.getD j 0 *
    bitF (statesOfB (inState 12 col) 4 (z/4096) (z%4096) j)

def parentDelta (c : KClaim E2) (s : Stack) :=
  rowValue (parentColumn s) c 2501 - rowValue (Placement.column s) c 2501

theorem bottom_delta (s : Stack) (c : KClaim E2) :
    claimSumB (statesOfB (inState 12 (parentColumn s)) 4) 12 c.point c.weights =
      spongeValue false c s + parentDelta c s := by
  rw [← sub_eq_iff_eq_add']
  unfold spongeValue
  simp only [Bool.false_eq_true,ite_false,claimSumB,← sum_sub_distrib]
  rw [sum_eq_single_of_mem 2501 (mem_range.mpr (by decide))]
  · rw [ite_eq_left (show activeZB 12 2501 by decide),ite_eq_left (show activeZB 12 2501 by decide)]
    rfl
  · intro z _ h
    have e := same_state s (z/4096) (z%4096) (by omega) (by omega)
    simp only [statesOfB,segStateB,show 4-4 = (0:Nat) by decide,roundsFrom_zero,
      show (2:Nat)^12 = 4096 by decide,e,sub_self]

end
end Packed674.Shared.PrivateGrid

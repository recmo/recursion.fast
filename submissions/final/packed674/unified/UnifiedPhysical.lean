import UnifiedTranspose

namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
noncomputable section

def coefficients (claim : KClaim E2) (k : Fin 32) (i : Fin (2^21)) :=
  spFrobWtB 0 12 claim k (boolPt 21 i)

def physicalWeight (top : Bool) (claim : KClaim E2) (k : Fin 32) :=
  transpose top (coefficients claim k)

theorem physical_ma (top : Bool) (claim : KClaim E2) (k : Fin 32) :
    IsMA 21 (physicalWeight top claim k) := transpose_ma _ _

def spongeValue (top : Bool) (claim : KClaim E2) (q : Stack) :=
  claimSumB (if top then topStateOf 12 (column q) (output q) else statesOfB (inState 12 (column q)) 4)
      12 claim.point claim.weights

theorem virtual_sum (top : Bool) (claim : KClaim E2) (hs : ClaimShapeB 12 claim)
    (q : Stack) (low : ∀ i < 2^21, q i ∈ Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ i : Fin (2^21), coefficients claim k i * ofK2 (virtualStack top q i)) =
    spongeValue top claim q := by
  have h : ∀ i < 2^21, virtualStack top q i ∈ Subfield32.low := by
    intro i hi
    exact Read.low low (Nat.mod_lt i (by decide : 0 < 2)) (read_ok top (i := i/2) (by omega))
  unfold coefficients spongeValue
  rw [spFrobWtB_sum_off 0 12 (by decide) (by decide) _ claim hs h, unpack_virtual]
  refine claimSumB_congr 12 (fun m x j hm hx hj => ?_) _ _
  cases top
  · exact bottom_endpoint q m x j hj
  · exact top_endpoint q hm (by omega) hj

/-- Apply the transpose to all 32 conjugates. Evaluation on the zero stack
    accounts for public Keccak padding, independently of the witness. -/
theorem physical_sum (top : Bool) (claim : KClaim E2) (hs : ClaimShapeB 12 claim)
    (q : Stack) (low : ∀ i < 2^21, q i ∈ Subfield32.low) :
    (∑ k : Fin 32, frobE2 k.1
      (∑ i : Fin (2^21), physicalWeight top claim k (boolPt 21 i) * ofK2 (q i))) +
    spongeValue top claim (fun _ => 0) = spongeValue top claim q := by
  rw [← virtual_sum top claim hs (fun _ => 0) (fun _ _ => Subfield32.low.zero_mem),
    ← virtual_sum top claim hs q low, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← frobE2_add]
  unfold physicalWeight
  apply congrArg (frobE2 k.val)
  exact transpose_dot (n := 2^21) rfl top (coefficients claim k) q

def physicalClaim (top : Bool) (claim : KClaim E2) (q : Stack) : Prop :=
  claim.value - spongeValue top claim (fun _ => 0) =
    ∑ k : Fin 32, frobE2 k.1
      (∑ i : Fin (2^21), physicalWeight top claim k (boolPt 21 i) * ofK2 (q i))

theorem physical_iff (out : SpOutB) (hs : SpongeShapeB 12 out)
    (q : Stack) (low : ∀ i < 2^21, q i ∈ Subfield32.low) :
    physicalClaim false out.1 q ∧ physicalClaim true out.2 q ↔
      SpongeClaimsB 12 25 (column q) (output q) out := by
  unfold physicalClaim
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, physical_sum false _ hs.1 q low,
      physical_sum true _ hs.2 q low]
  rfl

end
end Packed674.Unified.Terminal.Placement

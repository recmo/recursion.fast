import ParentPayload

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32 Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
open Packed674.Halving Packed674.Compact.Batch
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def limbCoeff (c : KClaim E2) (i a : Nat) (k : Fin 32) :=
  ∑ b : Fin 32, tau32E2 b * invFrobE2 k.val (encodeTW (laneWeight c i) a b.val)

def laneTerms (s : Stack) (c : KClaim E2) (i : Nat) (k : Fin 32) :=
  ∑ a ∈ range 2, limbCoeff c i a k * ofK2 (s (2*source i+a))

def parentTerms (s : Stack) (c : KClaim E2) (k : Fin 32) :=
  invFrobE2 k.val (eqAtF c.point 2501) * ∑ i ∈ range 8, laneTerms s c i k

theorem source_bound {i a : Nat} (hi : i < 8) (ha : a < 2) :
    2 * source i + a < 2^21 := by
  unfold source yAddr states rows
  omega

theorem lane_terms (s : Stack) (c : KClaim E2) (low : ∀ i < 2^21, s i ∈ Subfield32.low)
    (i : Nat) (hi : i < 8) :
    ∑ k : Fin 32, frobE2 k.val (laneTerms s c i k) = laneSum s c i := by
  have h (a : Nat) (ha : a < 2) := low _ (source_bound hi ha)
  unfold laneSum unpackStack32
  rw [sum_bitF_unpack_eq_encodeTW _ (show s (2*source i) ∈ Subfield32.low from h 0 (by decide)) (h 1 (by decide))]
  simp only [laneTerms,frobE2_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have e : (if a = 0 then s (2*source i) else s (2*source i+1)) = s (2*source i+a) := by
    have := mem_range.mp ha
    interval_cases a <;> rfl
  rw [e]
  simp only [limbCoeff,sum_mul,frobE2_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [bitOf32_eq_tr32 (h a (mem_range.mp ha)) b,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [frobE2_mul,frobE2_mul,frobE2_invFrobE2,frobE2_mul]
  ring

theorem parent_terms (s : Stack) (c : KClaim E2) (low : ∀ i < 2^21, s i ∈ Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.val (parentTerms s c k) = payload c s := by
  rw [payload_sum]
  simp only [parentTerms,frobE2_mul,frobE2_invFrobE2,frobE2_sum,← mul_sum]
  rw [sum_comm]
  exact congrArg (eqAtF c.point 2501 * ·)
    (sum_congr rfl fun i hi => lane_terms s c low i (mem_range.mp hi))

def slices (p : HiddenEnd) (s : Stack) (μ : E2) (k : Fin 32) :=
  Grid.Compact.terms p.sp p.wire μ s k + parentTerms s p.sp.1 k

attribute [local irreducible] Batch.actual atPoint payload Grid.Compact.terms parentTerms
theorem slices_value (p : HiddenEnd) (s : Stack) (μ : E2)
    (low : ∀ i < 2^21, s i ∈ Subfield32.low) (hs : SpongeShapeB 12 p.sp) :
    value σ (slices p s μ) (2^5) (initial (incoming p μ)) = observed p s μ := by
  have h := Grid.Compact.terms_eq p.sp p.wire μ s low hs
  rw [show (2:Nat)^5 = 32 by decide,Halving.start] at h ⊢
  unfold claim at h ⊢
  simp only [slices,map_add,sum_add_distrib]
  rw [h]
  change _ + (∑ k : Fin 32, frobE2 k.val (parentTerms s p.sp.1 k)) = _
  rw [parent_terms s _ low]
  unfold observed HiddenEnd.wire
  dsimp only
  rw [add_right_comm,add_right_comm _ _ (payload _ _)]

end
end Packed674.Shared.PrivateGrid

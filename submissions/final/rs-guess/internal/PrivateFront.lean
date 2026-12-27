import ParentTower

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Lvm Lvm.E2V Lvm.E2T Lvm.ASM Lvm6 Lvm6.V Lvm6.KBB Lvm6.Ring
open Packed674.Unified.Terminal Packed674.Columns14.Internal
open Packed674.Halving Packed674.Compact.Batch
open RecursionFast
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] liveCache liveLay liveOk checkedData baseEntries blocks physical
  slices observed incoming

structure EndClaim where
  p : HiddenEnd
  ρ : E2
  μ : E2
  a : State E2

def Shape (p : HiddenEnd) :=
  SpongeShapeB 12 p.sp ∧ p.ry.length = 21 ∧ p.groups.length = 6 ∧
  p.point.length = 44 ∧ p.weights.length = 30 ∧ p.point.drop 23 = p.ry

def EndClaim.holds (x : Hdr) (stmt : Digest) (s : Stack) (e : EndClaim) :=
  (∑ k, e.a.weights k * slices e.p s e.μ k) + defect e.p x stmt s e.ρ = e.a.target

def front : VerifierProgram EndClaim :=
  hiddenJoined (augment baseEntries physical) >>= fun p =>
  e2Sample 4 >>= fun ρ =>
  e2Sample 2 >>= fun μ =>
  Packed674.Compact.Batch.program 5 (initial (incoming p μ)) >>= fun a =>
  pure ⟨p,ρ,μ,a⟩

def halfSpec (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ μ : E2)
    (low : ∀ i < 2^21, s i ∈ Subfield32.low) (hs : SpongeShapeB 12 p.sp) :
    Spec (Packed674.Compact.Batch.program 5 (initial (incoming p μ)))
      (fun _ => ¬ (observed p s μ = incoming p μ ∧ defect p x stmt s ρ = 0))
      (fun a _ => ¬ EndClaim.holds x stmt s ⟨p,ρ,μ,a⟩) Params17BS.εIB_enn 0 0 := by
  let D := fun _ : List Ev => (Set.univ : Set Unit)
  have st : Stable D := fun _ _ _ => rfl
  have card : ∀ h, (D h).ncard ≤ 1 := fun _ => by simp [D]
  refine (Packed674.Compact.Batch.spec st card Grid.Compact.coin (fun _ => slices p s μ)
    (fun _ => defect p x stmt s ρ) 5 (initial (incoming p μ))).mono
    ?_ ?_ Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ hd _ _ h
    exact hd ⟨(slices_value p s μ low hs).symm.trans h.1,h.2⟩
  · intro _ _ hd h
    exact hd () (Set.mem_univ _) h

def frontSpec (valid : liveOk = true) (check : checkedData.1 = true)
    (x : Hdr) (stmt : Digest) (s : Stack) (low : ∀ i < 2^21, s i ∈ Subfield32.low) :
    Spec front (fun _ => ¬ (good x s ∧ stmt = Lvm.KSponge.stDigest (Placement.st s 2501)))
      (fun e _ => Shape e.p ∧ ¬ e.holds x stmt s) Params17BS.εIB_enn 0 0 := by
  unfold front
  refine (start valid check x s stmt).bind' fun p => ?_
  by_cases hs : Shape p
  · refine ((mixSpec p x stmt s hs.2.2.1).mono (fun _ h => h.2.2.2.2.2.2)
      (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun ρ => ?_
    refine (muSpec p x stmt s ρ).bind' fun μ => ?_
    refine (halfSpec p x stmt s ρ μ low hs.1).bind' fun a => ?_
    exact (Spec.ret (Post := fun e _ => Shape e.p ∧ ¬ e.holds x stmt s)
      (⟨p,ρ,μ,a⟩ : EndClaim)).mono (fun _ h => ⟨hs,h⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ h => hs ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end Packed674.Shared.PrivateGrid

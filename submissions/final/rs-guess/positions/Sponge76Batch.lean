import Sponge76Residual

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

open Packed674.Halving Packed674.Compact.Batch
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Lvm.ASM
open scoped ENNReal Classical

def incoming (b t : KClaimF) (bits mu : E2) :=
  b.value.toE2 + (Capture.padding b).toE2 + mu * t.value.toE2 + (mu*mu)*bits

def observed (b t : KClaimF) (bits mu : E2) :=
  evaluate (fun k => layerDecoded z b false k + parentDecoded z b k) +
    mu * evaluate (fun k => layerDecoded z t true k) + (mu*mu)*bits

theorem initial_value (b t : KClaimF) (mu target : E2) :
    Halving.value σ (slices z b t mu) 32 (initial target) =
      evaluate (fun k => layerDecoded z b false k + parentDecoded z b k) +
        mu * evaluate (fun k => layerDecoded z t true k) := by
  rw [Halving.start]
  change evaluate (slices z b t mu) = _
  unfold slices
  rw [evaluate_add,evaluate_mul]

theorem final_value (r : Result) :
    (∑ k : Fin 32, partDecoded z r k) =
      ∑ k : Fin 32, ((Packed674.Compact.Batch.decode r.core.state).weights k *
        slices z r.core.sp.1 r.core.sp.2 r.core.μ.toE2 k) := rfl

def muSpec (b t : KClaimF) (actualBits claimedBits : E2) (R : Prop) :
    Spec (e2Sample 2)
      (fun _ => ¬ (SpongeClaimsB 12 25 (spongeColumn z) (outWord z) (b.dec,t.dec) ∧
        actualBits = claimedBits ∧ R))
      (fun mu _ => ¬ (observed z b t actualBits mu = incoming b t claimedBits mu ∧ R))
      Params17BS.εIB_enn 0 0 := by
  let D := fun _ : List Ev => (Set.univ : Set Unit)
  have st : Stable D := fun _ _ _ => rfl
  have card : ∀ h, (D h).ncard ≤ 1 := fun _ => by simp [D]
  refine (doomE2SampleSpec (εmax := εS) (T := 0) st card (g := 2)
    (fun _ => (evaluate (fun k => layerDecoded z b false k + parentDecoded z b k) =
      b.value.toE2 + (Capture.padding b).toE2 ∧
      evaluate (fun k => layerDecoded z t true k) = t.value.toE2 ∧ actualBits = claimedBits) ∧ R)
    (fun mu _ => observed z b t actualBits mu = incoming b t claimedBits mu ∧ R)
    (errG 2 2) (fun _ h => Packed674.Shared.PrivateGrid.quadratic _ _ _ _ _ _ _ h)
    (errG_le_εS (by unfold grpEps epsS; norm_num))).mono ?_ ?_ Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ hd _ _ h
    obtain ⟨⟨a,d,e⟩,r⟩ := h
    exact hd ⟨⟨bottom_correct z b a,top_correct z t d⟩,e,r⟩
  · intro _ _ hd h
    exact hd () (Set.mem_univ _) h

end
end Trial.Entry.Capture.Sponge

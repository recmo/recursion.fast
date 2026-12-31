import BitValue76

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 75000
set_option maxRecDepth 8192
noncomputable section

variable (z : Idx → E2)

open Packed674.Halving Packed674.Compact.Batch
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Lvm.ASM
open scoped ENNReal Classical

def actualBits (ry : List FE2) :=
  atPoint (2^21) (ry.map FE2.toE2) (bits (Bridge.unpack z))

def sliceAt (b t : KClaimF) (ry : List FE2) (mu : E2) (k : Fin 32) :=
  slices z b t mu k + invFrobE2 k.val (mu*mu) * bitSlice z ry k

theorem slice_result (r : Result) :
    sliceAt z r.core.sp.1 r.core.sp.2 r.core.wire.ry r.core.μ.toE2 = combinedSlice z r := rfl

theorem evaluate_slice (b t : KClaimF) (ry : List FE2) (mu : E2)
    (len : ry.length = 21) :
    evaluate (sliceAt z b t ry mu) = observed z b t (actualBits z ry) mu := by
  unfold sliceAt observed slices actualBits
  rw [evaluate_add,evaluate_mul,bit_value z _ len,evaluate_add,evaluate_mul]

def close (v : Fin 32 → E2) (shift : E2) (a : State E2) : Prop :=
  (∑ k, a.weights k * v k) + shift = a.target

def halfSpecUsing (v : Fin 32 → E2) (observedValue target shift : E2)
    (startEq : evaluate v = observedValue) :
    Spec (Packed674.Compact.Batch.program 5 (initial target))
      (fun _ => ¬ (observedValue = target ∧ shift = 0))
      (fun a _ => ¬ close v shift a) Params17BS.εIB_enn 0 0 := by
  let D := fun _ : List Ev => (Set.univ : Set Unit)
  have st : Stable D := fun _ _ _ => rfl
  have card : ∀ h, (D h).ncard ≤ 1 := fun _ => by simp [D]
  refine (Packed674.Compact.Batch.spec st card Grid.Compact.coin (fun _ => v)
    (fun _ => shift) 5 (initial target)).mono
    ?_ ?_ Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ hd _ _ h
    have e : Halving.value σ v (2^5) (initial target) = observedValue :=
      (Halving.start σ v target).trans startEq
    exact hd ⟨e.symm.trans h.1,h.2⟩
  · intro _ _ hd h
    exact hd () (Set.mem_univ _) h

def halfSpec (r : Result) (shift : E2) (len : r.core.wire.ry.length = 21) :
    let b := r.core.sp.1
    let t := r.core.sp.2
    let mu := r.core.μ.toE2
    let target := incoming b t r.core.wire.wEval.toE2 mu
    Spec (Packed674.Compact.Batch.program 5 (initial target))
      (fun _ => ¬ (observed z b t (actualBits z r.core.wire.ry) mu = target ∧ shift = 0))
      (fun a _ => ¬ close (combinedSlice z r) shift a) Params17BS.εIB_enn 0 0 :=
  halfSpecUsing _ _ _ shift (combined_initial z r len)

def halfSpecAt (b t : KClaimF) (ry : List FE2) (claimedBits mu shift : E2)
    (len : ry.length = 21) :
    Spec (Packed674.Compact.Batch.program 5 (initial (incoming b t claimedBits mu)))
      (fun _ => ¬ (observed z b t (actualBits z ry) mu = incoming b t claimedBits mu ∧ shift = 0))
      (fun a _ => ¬ close (sliceAt z b t ry mu) shift a) Params17BS.εIB_enn 0 0 :=
  halfSpecUsing _ _ _ shift (evaluate_slice z b t ry mu len)

def batched (b t : KClaimF) (claimedBits : E2) : VerifierProgram (E2 × State E2) :=
  e2Sample 2 >>= fun mu =>
  Packed674.Compact.Batch.program 5 (initial (incoming b t claimedBits mu)) >>= fun a =>
  pure (mu,a)

def batchedSpec (b t : KClaimF) (ry : List FE2) (claimedBits shift : E2)
    (len : ry.length = 21) :
    Spec (batched b t claimedBits)
      (fun _ => ¬ (SpongeClaimsB 12 25 (spongeColumn z) (outWord z) (b.dec,t.dec) ∧
        actualBits z ry = claimedBits ∧ shift = 0))
      (fun e _ => ¬ close (sliceAt z b t ry e.1) shift e.2) Params17BS.εIB_enn 0 0 := by
  unfold batched
  refine (muSpec z b t (actualBits z ry) claimedBits (shift = 0)).bind' fun mu => ?_
  refine (halfSpecAt z b t ry claimedBits mu shift len).bind' fun a => ?_
  exact Spec.ret (εmax := Params17BS.εIB_enn) (T := 0)
    (Post := fun (e : E2 × State E2) _ => ¬ close (sliceAt z b t ry e.1) shift e.2) (mu,a)

end
end Trial.Entry.Capture.Sponge

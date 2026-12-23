import UnifiedWire
import TerminalStorage

namespace Packed674.Unified.Terminal.Wire
open Lvm6 Lvm6.Ty Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm6.PhB (wireSumQ2B errsB_at)
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

structure Result where
  eval : Batch.Evaluation
  coeff : E2
  value : E2

def phase (ly : Lay) : VerifierProgram Result :=
  zeroProgE >>= fun z =>
    wireSumQ2B z.2 >>= fun w =>
      pure ⟨⟨w.2.1.1, w.2.2⟩, wireME program ly w.1 z.1 w.2.1.1, w.2.1.2⟩

def Result.valid (res : Result) (pub : Nat → K) (q : Stack) :=
  res.value = res.coeff * Placement.atPoint (2^21) res.eval.ry (Placement.view q pub)

theorem atPoint_eq (r : List E2) (hr : r.length = yVars) (q : Stack) (pub : Nat → K) :
    mleYE r (zwE (words q pub)) = Placement.atPoint (2^21) r (Placement.view q pub) := by
  unfold mleYE Placement.atPoint
  rw [hr]
  exact Finset.sum_congr rfl fun y _ => congrArg (eqAtF r y * ·) (kG_ofBF64 _)

def phaseSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (stk : β → Stack) (R : β → Prop)
    (ly : Lay) (ok : ly.Ok program) (pub : Nat → K) :
    Spec (phase ly)
      (Doomed C fun q => WiringRelE program ly (words (stk q) pub) ∧ R q)
      (fun res h => res.eval.ry.length = yVars ∧ Doomed C (fun q => res.valid pub (stk q) ∧ R q) h)
      Lvm6.Ty.εI 0 0 := by
  let zq := fun q => words (stk q) pub
  unfold phase
  refine ((zeroSpecE program ly zq R hst hcard errsB_at.tau errsB_at.zero errsB_at.tLe).mono
    (fun _ hd => Doomed.mono hd fun q h => ⟨wiringRelE_of_zeroOn program ly ok _ h.1, h.2⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun z => ?_
  refine (wireSpec program ly zq R hst hcard ok errsB_at.gamma errsB_at.wire errsB_at.tLe
    z.1 z.2).bind' fun w => ?_
  refine (Spec.ret (Post := fun res h => res.eval.ry.length = yVars ∧
      Doomed C (fun q => res.valid pub (stk q) ∧ R q) h)
    (⟨⟨w.2.1.1, w.2.2⟩, wireME program ly w.1 z.1 w.2.1.1, w.2.1.2⟩ : Result)).mono
    (fun _ hp => ⟨hp.1, Doomed.mono hp.2 fun q h => ⟨?_, h.2⟩⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl
  change w.2.1.2 = wireGE program ly (words (stk q) pub) w.1 z.1 w.2.1.1
  unfold wireGE
  rw [atPoint_eq _ hp.1]
  exact h.1

end
end Packed674.Unified.Terminal.Wire

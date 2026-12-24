import PackedBEEPPureRecover
import PackedBEEPCascade
import PackedBEEPFrontStack

namespace Packed674.BEEP
open LeanVM.Protocol.Whir
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open Machine Wire Machine.Future
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

theorem packed_degree (k : Fin 3) (lo hi : Nat → E2) :
    (polynomial k lo hi).natDegree ≤ Recovery.degree k := by
  have large : RowFold.terms k ≤ Recovery.degree k+1 := by fin_cases k <;> decide
  exact Nat.le_of_lt_succ ((Basis.expanded_degree k (fullInput k lo hi)).trans_le large)

def PureObtained (d : Inputs) (k : Fin 3) (s : Wire.State) (b : Block) (W : Weight) :=
  let T := d.message k b
  DegLE (Recovery.degree k) T ∧ Candidate k (d.x k) (d.data k) W s.2.1.toE2 b.first.data.cs T

def PureRecover (d : Inputs) (L : Log) (k : Fin 3) (s : Wire.State) (b : Block)
    (W : Weight) (P : E2[X]) (req : Request) :=
  Settled L k s b W P req → P.natDegree ≤ Recovery.degree k → PureObtained d k s b W

namespace Execution
variable {L : Log} {c : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {e : Execution} {W : Weight}

theorem Run.pure_cascade (h : e.Run L c target initial eq) (d : Inputs)
    (hw : Ignores 15 W)
    (front : projected e.first.block W (baseView e.middle.block e.last e.poly) = eq.required.toE2)
    (clean : ¬FullBad L) (p₁ p₀ : Plan)
    (live₁ : (book p₁ L).failed = false) (live₀ : (book p₀ L).failed = false)
    (assign₁ : (groupSeg e.middle.groupStart e.j).Assigned L p₁ (9+(tree 1).draws)
      (e.middle.event 1 2 (d.message 2 e.last) (e.middleWeight W)))
    (assign₀ : (groupSeg e.first.groupStart e.i).Assigned L p₀ (9+(tree 0).draws)
      (e.first.event 0 1 (d.message 1 e.middle.block) W))
    (recover₂ : PureRecover d L 2 e.b e.last (e.finalWeight W) (terminalPoly e.poly) e.request)
    (recover₁ : PureRecover d L 1 e.a e.middle.block (e.middleWeight W)
        (e.middle.result 1 2 (d.message 2 e.last)) e.middle.request)
    (recover₀ : PureRecover d L 0 (e.start target initial eq) e.first.block W
        (e.first.result 0 1 (d.message 1 e.middle.block)) e.first.request) :
    PureObtained d 0 (e.start target initial eq) e.first.block W := by
  have deg : (terminalPoly e.poly).natDegree ≤ Recovery.degree 2 := by
    rw [← polynomial_last (fun _ => 0) e.poly]
    exact packed_degree _ _ _
  have two := recover₂ (h.settle_last front) deg
  have one := recover₁ (h.settle_middle _ p₁ clean live₁ assign₁ two.2.1) (packed_degree _ _ _)
  exact recover₀ (h.settle_first hw _ p₀ clean live₀ assign₀ one.2.1) (packed_degree _ _ _)

open Lvm6.V Basis
theorem Run.pure_stack (h : e.Run L c target initial eq) (d : Inputs)
    {cl : FClaim} (val : cl.v = target) {plan : Plan}
    (clean : ¬FullBad L) (live : (book plan L).failed = false)
    (assigned : (groupSeg e.u e.v).Assigned L plan 4
      (mixLoss (d.message 0 e.first.block) (frontWord cl) target.toE2 e.answers))
    (out : PureObtained d 0 (e.start target initial eq) e.first.block
      (frontWeight (frontWord cl) eq.lambda.toE2)) :
    Ring.Claim.Holds 21 cl.dec
      (fun u => stackOf (stackPacked (d.message 0 e.first.block)) (bitsToNat u)) :=
  h.stack val clean live _ assigned out.2.1

end Execution
end
end Packed674.BEEP

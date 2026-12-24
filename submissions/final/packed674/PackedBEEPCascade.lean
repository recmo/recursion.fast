import PackedBEEPRecover

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open Machine Wire Machine.Future
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

-- The chosen message only depends on the completed coordinates, committed
-- bytes, and seed tests. These inputs are already available at the previous
-- layer's draw and at its subsequent batching challenge.
structure Inputs where
  x : ∀ k : Fin 3, Position k → Word
  data : ∀ k : Fin 3, Position k → ByteArray

def Inputs.message (d : Inputs) (k : Fin 3) (b : Block) :=
  select (d.x k) (d.data k) b.first.data.cs

def Obtained (d : Inputs) (k : Fin 3) (s : Wire.State) (b : Block) (W : Weight) (t : St) :=
  let T := d.message k b
  X.Inv t.M ∧ DegLE (Recovery.degree k) T ∧
    Candidate k (d.x k) (d.data k) W s.2.1.toE2 b.first.data.cs T ∧ DecodedAt k T t.M

namespace Execution

variable {L : Log} {c : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {e : Execution} {W : Weight}

theorem Run.cascade (h : e.Run L c target initial eq) (d : Inputs)
    (hw : Ignores 15 W)
    (front : projected e.first.block W (baseView e.middle.block e.last e.poly) = eq.required.toE2)
    (clean : ¬FullBad L) (p₁ p₀ : Plan)
    (live₁ : (book p₁ L).failed = false) (live₀ : (book p₀ L).failed = false)
    (assign₁ : (groupSeg e.middle.groupStart e.j).Assigned L p₁ (9+(tree 1).draws)
      (e.middle.event 1 2 (d.message 2 e.last) (e.middleWeight W)))
    (assign₀ : (groupSeg e.first.groupStart e.i).Assigned L p₀ (9+(tree 0).draws)
      (e.first.event 0 1 (d.message 1 e.middle.block) W))
    (t₂ t₁ t₀ : St) (invariant : Fin 3 → St → Prop)
    (recover₂ : Settled L 2 e.b e.last (e.finalWeight W) (terminalPoly e.poly) e.request →
      Obtained d 2 e.b e.last (e.finalWeight W) t₂ ∧ invariant 2 t₂)
    (recover₁ : Obtained d 2 e.b e.last (e.finalWeight W) t₂ ∧ invariant 2 t₂ →
      Settled L 1 e.a e.middle.block (e.middleWeight W)
        (e.middle.result 1 2 (d.message 2 e.last)) e.middle.request →
      Obtained d 1 e.a e.middle.block (e.middleWeight W) t₁ ∧ invariant 1 t₁)
    (recover₀ : Obtained d 1 e.a e.middle.block (e.middleWeight W) t₁ ∧ invariant 1 t₁ →
      Settled L 0 (e.start target initial eq) e.first.block W
        (e.first.result 0 1 (d.message 1 e.middle.block)) e.first.request →
      Obtained d 0 (e.start target initial eq) e.first.block W t₀) :
    Obtained d 0 (e.start target initial eq) e.first.block W t₀ := by
  have two := recover₂ (h.settle_last front)
  have one := recover₁ two (h.settle_middle _ p₁ clean live₁ assign₁ two.1.2.2.1.1)
  exact recover₀ one (h.settle_first hw _ p₀ clean live₀ assign₀ one.1.2.2.1.1)

end Execution
end
end Packed674.BEEP

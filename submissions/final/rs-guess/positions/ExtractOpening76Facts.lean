import PublicLayer76
import PublicTerminal76
import ExtractOpening76Sites
import ExtractOpening76Region
import PublicInputs76

namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning
open Machine Machine.Cascade RowFold Extractor
open LeanVM.Parameters Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open _root_.Trial.Entry (recoverPrefix)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 850000

structure PublicData where
  cs : Fin 3 → Array (FE2 × FE2)
  high : Fin 3 → Array FE2

def PublicCaptured (pre : PublicChain.Prefix) (c : Digest) (π : Proof) (L : Log) (e : PublicData) :=
  ∀ k, PublicChain.Captured L (pre.replayPrefix c π L) k (e.cs k)

def PublicLayerFacts (π : Proof) (L : Log) (k : Fin 3) (cs : Array (FE2 × FE2)) (p : Array FE2)
    (P : E2[X]) (T : Tup E2 4) : Prop :=
  ∃ j : Fin L.length, ∃ root x, PublicInput.RootBytes k π root ∧ PublicPolyLog.Source k π L p ∧
    PublicRoot (tree k) L root j ∧ PublicMatches k L (L.take (j.val+1)) root cs P T x

theorem PublicLayerFacts.degree {π : Proof} {L : Log} {k : Fin 3} {cs : Array (FE2 × FE2)}
    {p : Array FE2} {P : E2[X]} {T : Tup E2 4} (h : PublicLayerFacts π L k cs p P T) :
    DegLE (Recovery.degree k) T := by
  obtain ⟨_,_,_,_,_,_,m⟩ := h
  exact m.degree

structure PublicFacts (pre : PublicChain.Prefix) (c : Digest) (π : Proof) (L : Log)
    (e : PublicData) (T₀ T₁ T₂ : Tup E2 4) : Prop where
  prior : ∃ p, recoverPrefix true c π L = some p
  history : PublicCaptured pre c π L e
  last : PublicLayerFacts π L 2 (e.cs 2) (e.high 2) (BEEP.terminalPoly (terminalPad (e.high 2) 101)) T₂
  middle : PublicLayerFacts π L 1 (e.cs 1) (e.high 1)
    (full (shift 1) (interleaved 2 T₂) (e.high 1)) T₁
  first : PublicLayerFacts π L 0 (e.cs 0) (e.high 0)
    (full (shift 0) (interleaved 1 T₁) (e.high 0)) T₀

end
end Packed674.Columns14.Input

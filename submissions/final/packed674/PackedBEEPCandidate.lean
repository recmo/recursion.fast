import PackedBEEPReduction
import PackedRecoverBEEP
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}

-- The initial invariant only needs the public weight, seed tests and completed chart data.
def Candidate (k : Fin 3) (x : Position k → Word) (data : Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (T : Tup E2 4) : Prop :=
  W T = claim ∧ Adaptive.passes cs T ∧ ∃ R ∈ Charts.choices x,
    agreement k + 2 ≤ (agree (Charts.domain x) T (lanesWord (Charts.rows x data R))).card

def initialLayer (k : Fin 3) (x : Position k → Word) (data : Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (R : Finset (Position k)) : BEEP.LayerState x 4 :=
  ⟨lanesWord (Charts.rows x data R),W,claim,fun T => ¬Candidate k x data W claim cs T⟩

theorem initial_safe (k : Fin 3) (x : Position k → Word) (data : Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (R : Finset (Position k)) (h : R ∈ Charts.choices x) :
    BEEP.safe (Charts.domain x) (Recovery.degree k) (agreement k + 2)
      (initialLayer k x data W claim cs R) cs := by
  intro T _ enough bad eq
  exact bad.1 ⟨eq,bad.2,R,h,enough⟩

end
end Packed674.Machine

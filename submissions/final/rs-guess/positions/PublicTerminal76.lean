import PublicRoot76
import PublicResources76
import PublicStage76

namespace Packed674.Columns14.PublicTagged
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
def public_terminal (p : PublicChain.Prefix) (finish : XIR) : XIR :=
  public_indexed (public_ingest (Input.stagedSetup (bitPrepare (.seq setLimits (PublicChain.stage p))))) finish

def FinishBounds (finish : XIR) := ∀ t,
  SafeStage finish ∧ outs finish t ≤ outCap ∧ sizeIR finish ≤ 302000 ∧
    Lvm.X.cost finish t ≤ 832000000000

theorem public_resources (p : PublicChain.Prefix) (finish : XIR) (bounds : FinishBounds finish) :
    PublicMachine.TerminalOk76 (public_terminal p finish) ∧ sizeIR (public_terminal p finish) ≤ 793000 := by
  let pre := bitPrepare (.seq setLimits (PublicChain.stage p))
  have st (i : Fin 3) : SafeStage (pre i) ∧ hasOut (pre i) = false := by
    obtain ⟨a,b,_⟩ := setLimits_static 0
    obtain ⟨c,d,_⟩ := (PublicChain.stage_static p)
    obtain ⟨e,f,_⟩ := bitInputs_static i 0
    unfold pre bitPrepare
    split
    · exact ⟨(a.seq c).seq e,by simp [hasOut,b,d,f]⟩
    · exact ⟨e,f⟩
  have setup (i : Fin 3) : SafeStage (Input.stagedSetup pre i) ∧
      hasOut (Input.stagedSetup pre i) = false :=
    ⟨(st i).1.seq (Input.rebuild_static i 0).1,by
      simp only [Input.stagedSetup,hasOut,(st i).2,(Input.rebuild_static i 0).2.1,Bool.or_self]⟩
  -- The last layer loads the tagged polynomial and needs no lower stage.
  have n : sizeIR (Input.stagedSetup pre 0) + sizeIR (Input.stagedSetup pre 1) +
      sizeIR (Input.stagedSetup pre 2) ≤ 314000 := by
    have := (setLimits_static 0).2.2.1
    have := (PublicChain.stage_static p).2.2.1
    have := (bitInputs_static 0 0).2.2.1
    have := (bitInputs_static 1 0).2.2.1
    have := (bitInputs_static 2 0).2.2.1
    have := (Input.rebuild_static 0 0).2.2.1
    have := (Input.rebuild_static 1 0).2.2.1
    have top : sizeIR (Input.rebuild 2) ≤ 16730 := (Input.build_static 2 0).2.2.2.1
    simp only [Input.stagedSetup,pre,bitPrepare,show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,sizeIR]
    omega
  have m := (bounds 0).2.2.1
  refine (public_probe_resources (Input.stagedSetup pre) finish (fun i => (setup i).1)
    (fun i => (setup i).2) (bounds 0).1 (fun t => (bounds t).2.1) (by omega) ?_)
  intro t
  have := (bitInputs_static 0 t).2.2.2
  have := (bitInputs_static 1 t).2.2.2
  have := (bitInputs_static 2 t).2.2.2
  have := (Input.rebuild_static 0 t).2.2.2
  have := (Input.rebuild_static 1 t).2.2.2
  have := (Input.rebuild_static 2 t).2.2.2
  have := (bounds t).2.2.2
  have := (setLimits_static t).2.2.2
  have := (PublicChain.stage_static p).2.2.2 t
  simp only [Input.stagedSetup,pre,bitPrepare,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,Lvm.X.cost]
  omega

end Packed674.Columns14.PublicTagged

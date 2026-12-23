import PackedExtBegin
import PackedExtJoin

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

def stageInputs (k : Fin 3) : XIR :=
  .seq (readRoot k) (.seq (beginRoot k) (.seq (findCut k) (readHigh k)))

theorem stageInputs_static (k : Fin 3) (t : Nat) :
    SafeStage (stageInputs k) ∧ hasOut (stageInputs k) = false ∧
    sizeIR (stageInputs k) ≤ 6121 ∧ cost (stageInputs k) t ≤ 13363 := by
  obtain ⟨a,b,c,d⟩ := readRoot_static k t
  obtain ⟨e,_,f,g,h,i⟩ := beginRoot_static k t
  obtain ⟨j,l,m,n⟩ := findCut_static k t
  obtain ⟨o,p,q,r⟩ := readHigh_static k t
  have init : SafeStage (beginRoot k) := ⟨e,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' f s⟩
  refine ⟨a.seq (init.seq (j.seq o)),by simp only [stageInputs,hasOut,b,g,l,p,Bool.or_self],?_,?_⟩
  · rw [show lookMchgDynSize 0 = 370 by decide] at m
    simp only [stageInputs,sizeIR]; omega
  · rw [show lookMchgDynCost 0 = 7612 by decide] at n
    simp only [stageInputs,cost]; omega

def prepareInputs (chain : XIR) (k : Fin 3) : XIR :=
  if k = 2 then .seq chain (stageInputs k) else stageInputs k

theorem terminal_resources (chain : XIR) (safe : SafeStage chain) (quiet : hasOut chain = false)
    (size : sizeIR chain ≤ 216636) (steps : ∀ t, cost chain t ≤ 239999999959910 + 309*t) :
    TerminalOk (indexed (ingest (stagedSetup (prepareInputs chain))) finish) ∧
    sizeIR (indexed (ingest (stagedSetup (prepareInputs chain))) finish) ≤ 793000 := by
  apply staged_resources
  · intro i
    unfold prepareInputs
    split
    · exact safe.seq (stageInputs_static i 0).1
    · exact (stageInputs_static i 0).1
  · intro i
    unfold prepareInputs
    split <;> simp only [hasOut,quiet,(stageInputs_static i 0).2.1,Bool.or_self]
  · have := (stageInputs_static 0 0).2.2.1
    have := (stageInputs_static 1 0).2.2.1
    have := (stageInputs_static 2 0).2.2.1
    simp only [prepareInputs,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,sizeIR]
    omega
  · intro t
    have := (stageInputs_static 0 t).2.2.2
    have := (stageInputs_static 1 t).2.2.2
    have := (stageInputs_static 2 t).2.2.2
    specialize steps t
    simp only [prepareInputs,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,cost]
    omega

end Packed674.Machine

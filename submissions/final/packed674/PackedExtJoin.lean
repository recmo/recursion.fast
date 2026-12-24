import PackedExtLow
import PackedExtHigh
import PackedMaskCert

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

-- Level 2 transmits all coefficients. Earlier levels import the low
-- coefficients from the next decoder before its output storage is reused.
def rebuild : Fin 3 → XIR
  | 0 => .seq (lower 1) (build 0)
  | 1 => .seq (lower 2) (build 1)
  | 2 => build 2

theorem rebuild_static (l : Fin 3) (t : Nat) :
    SafeStage (rebuild l) ∧ hasOut (rebuild l) = false ∧
    sizeIR (rebuild l) ≤ 87423 ∧ cost (rebuild l) t ≤ 832870000001 := by
  have simple (p : XIR) (wf : WF p) (nl : NoLoopT p) : SafeStage p :=
    ⟨wf,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nl s⟩
  have both (k j : Fin 3) : SafeStage (.seq (lower j) (build k)) ∧
      hasOut (.seq (lower j) (build k)) = false ∧ sizeIR (.seq (lower j) (build k)) ≤ 87423 ∧
      cost (.seq (lower j) (build k)) t ≤ 832870000001 := by
    obtain ⟨a,b,c,d,e⟩ := lower_static j t
    obtain ⟨f,g,h,i,o⟩ := build_static k t
    refine ⟨(simple _ a b).seq (simple _ f g),by simp [hasOut,c,h],?_,?_⟩
    · rw [sizeIR]; omega
    · rw [cost]; omega
  fin_cases l
  · exact both 0 1
  · exact both 1 2
  · obtain ⟨a,b,c,d,e⟩ := build_static 2 t
    exact ⟨simple _ a b,c,d.trans (by decide),e.trans (by decide)⟩

def stagedSetup (prepare : Fin 3 → XIR) (k : Fin 3) := XIR.seq (prepare k) (rebuild k)

theorem staged_resources (prepare : Fin 3 → XIR)
    (safe : ∀ i, SafeStage (prepare i)) (quiet : ∀ i, hasOut (prepare i) = false)
    (size : sizeIR (prepare 0) + sizeIR (prepare 1) + sizeIR (prepare 2) ≤ 235000)
    (steps : ∀ t, cost (prepare 0) t + cost (prepare 1) t + cost (prepare 2) t ≤ 240000000000000 + 309*t) :
    TerminalOk (indexed (ingest (stagedSetup prepare)) finish) ∧
    sizeIR (indexed (ingest (stagedSetup prepare)) finish) ≤ 793000 := by
  apply probe_resources
  · exact fun i => (safe i).seq (rebuild_static i 0).1
  · intro i
    simp only [stagedSetup,hasOut,quiet,(rebuild_static i 0).2.1,Bool.or_self]
  · exact (finish_static 0).1
  · exact fun t => (finish_static t).2.1
  · have := (rebuild_static 0 0).2.2.1
    have := (rebuild_static 1 0).2.2.1
    have := (rebuild_static 2 0).2.2.1
    have := (finish_static 0).2.2.1
    simp only [stagedSetup,sizeIR]
    omega
  · intro t
    have := (rebuild_static 0 t).2.2.2
    have := (rebuild_static 1 t).2.2.2
    have := (rebuild_static 2 t).2.2.2
    have := (finish_static t).2.2.2
    specialize steps t
    simp only [stagedSetup,cost]
    omega

end Packed674.Machine

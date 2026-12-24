import DomainBridge
import PackedRecovery

namespace Packed674.Recovery
open Lvm.X Lvm6.Balanced.DomainLog

-- Each domain scan is a real XIR program derived from the previous BEEP entry.
theorem scans (t : Nat) :
    sizeIR (scan 0) + sizeIR (scan 1) + sizeIR (scan 2) = 564 ∧
    cost (scan 0) t + cost (scan 1) t + cost (scan 2) t ≤ 93 + 91*t := by
  obtain ⟨_,_,a,b⟩ := scan_static 0
  obtain ⟨_,_,c,d⟩ := scan_static 1
  obtain ⟨_,_,e,f⟩ := scan_static 2
  rw [a,c,e,b,d,f]
  omega

-- Conditional on the original per-lane bound. The packed machine still
-- needs its own layout proof for all 32 limbs of each received row.
def steps (i : Fin 3) : Nat :=
  let q := quota i
  37 + 28 * (2*(q+1)+2) + q*(112+244*(q+1))

theorem solve_estimate (work : Fin 3 → Nat)
    (bound : ∀ i, work i ≤ 32 * steps i) :
    work 0 + work 1 + work 2 ≤ 8424689845984 :=
  (Nat.add_le_add (Nat.add_le_add (bound 0) (bound 1)) (bound 2)).trans (by decide)
end Packed674.Recovery

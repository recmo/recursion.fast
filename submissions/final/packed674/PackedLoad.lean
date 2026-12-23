import PackedLift
import PackedDrift

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning PackedTable
open scoped NNReal
set_option maxRecDepth 5000

def tree : Fin 3 → Layer | 0 => .first | 1 => .middle | 2 => .last

-- The staging code between passes restores the commitment and cutoff.
def load (probe restore : Fin 3 → XIR) (k : Fin 3) : XIR :=
  .seq (Rows.collect k (probe k)) (.seq (restore k) ((tree k).batch k XB.mem6B pLSlot))

def work (probe restore : Fin 3 → XIR) (k : Fin 3) (t : Nat) :=
  domainSize k * cost (probe k) t + cost (restore k) t

theorem load_static (probe restore : Fin 3 → XIR) (k : Fin 3)
    (hp : Rows.SafeProbe (probe k)) (hr : SafeStage (restore k)) (ho : hasOut (restore k) = false) :
    SafeStage (load probe restore k) ∧ hasOut (load probe restore k) = false ∧
    sizeIR (load probe restore k) ≤ sizeIR (probe k) + sizeIR (restore k) + 20636 ∧
    ∀ t, cost (load probe restore k) t ≤ work probe restore k t +
      (37 + domainSize k * (52 + 10*Rows.quota k) + Rows.quota k * 185215) := by
  obtain ⟨w,n,o,sz,ct⟩ := Rows.collect_static k hp
  obtain ⟨w',n',o',sz',_⟩ := Layer.batch_static (tree k) k XB.mem6B pLSlot 0
  have a : SafeStage (Rows.collect k (probe k)) :=
    ⟨w,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' n s⟩
  have b : SafeStage ((tree k).batch k XB.mem6B pLSlot) :=
    ⟨w',fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' n' s⟩
  refine ⟨a.seq (hr.seq b),?_,?_,?_⟩
  · simp only [load,hasOut,o,ho,o',Bool.or_self]
  · simp only [load,sizeIR,sz]; omega
  · intro t
    have hu := (Layer.batch_static (tree k) k XB.mem6B pLSlot t).2.2.2.2
    simp only [load,cost,ct,work,Nat.mul_add]
    omega

theorem certificate_of_load (probe restore : Fin 3 → XIR) (finish : XIR)
    (hp : ∀ i, Rows.SafeProbe (probe i)) (hr : ∀ i, SafeStage (restore i))
    (ho : ∀ i, hasOut (restore i) = false) (hf : SafeStage finish)
    (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (probe 0) + sizeIR (restore 0) + sizeIR (probe 1) + sizeIR (restore 1) +
      sizeIR (probe 2) + sizeIR (restore 2) + sizeIR finish ≤ 691384)
    (hc : ∀ t, work probe restore 0 t + work probe restore 1 t + work probe restore 2 t +
      cost finish t ≤ 270000000000000 + 309*t)
    (pot : Digest → Log → ℝ≥0) (law : ∀ vk, RemainingLaw risk (pot vk))
    (extract : ∀ vk, TerminalExtraction (indexed (load probe restore) finish)
      (withDomain risk (pot vk)) vk) :
    CertificateR XB.declared6B (candidate (indexed (load probe restore) finish)) := by
  have h (k : Fin 3) := load_static probe restore k (hp k) (hr k) (ho k)
  refine certificate_with_domain _ finish (fun i => (h i).1) hf (fun i => (h i).2.1)
    hout ?_ ?_ pot law extract
  · have a := (h 0).2.2.1
    have b := (h 1).2.2.1
    have c := (h 2).2.2.1
    omega
  · intro t
    have a := (h 0).2.2.2 t
    have b := (h 1).2.2.2 t
    have c := (h 2).2.2.2 t
    specialize hc t
    norm_num [domainSize,Rows.quota,Recovery.quota] at a b c
    omega

end Packed674.Machine

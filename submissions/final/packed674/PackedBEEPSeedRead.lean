import PackedBEEPSeedTrail
import PackedBEEPAssign
import PackedBEEPStage

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {q : ByteArray} {p m : Nat} {s : Digest} {v : Proof}
variable {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Wire.Cursor}

def samplesAt (t : Log) (p : Nat) :=
  seedSamples (drawsAt t p 30) (seedBuffer t p)

theorem Trail.samplesAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+30 < m)
    (seed : Seeded L k initial c u) (a : At L v (p+30) u.st)
    (buf : (piece v (span (p+30))).extract 0 96 = u.pending) :
    Chain.samplesAt t p = initial.2 := by
  obtain ⟨run,anchor⟩ := seed.source
  obtain ⟨seg,_,_,_,fin,samples,_⟩ := seed_capture run anchor
  rw [Chain.samplesAt,h.drawsAt clean fin a hi.le,h.seedBuffer hi,buf,samples]

variable (x : Position k → Word) (p : Nat)
abbrev Base := Log → ByteArray → Log → LayerState x 4

def seedFeed (f : Base x) : Feed x 4 := fun pre q t =>
  (f pre q t,(samplesAt t p).toList)

theorem seedFeed_reads {f : Base x} {state : LayerState x 4} {cs : List Packed674.Sample}
    (read : (samplesAt t p).toList = cs)
    (base : ∀ pre tail, L = pre ++ tail → History pre q t → f pre q t = state) :
    Reads x (seedFeed x p f) q t state cs L := by
  intro pre tail eq hist
  exact Prod.ext (base pre tail eq hist) read

end
end Packed674.Machine.Chain

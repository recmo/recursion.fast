import PackedExtCascadeStep
import PackedHistoryPacket

namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning BEEP Machine.Future
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

variable {c : Digest} {π : Proof} {L : Log} {a : Packet} {d : Inputs} {r : Reader c π L}

structure Scheduled (a : Packet) (r : Reader c π L) (d : Inputs)
    (j₀ j₁ j₂ : Fin L.length) : Prop where
  entry₀ : RootEntry (tree 0) L a.initial.1 j₀
  entry₁ : RootEntry (tree 1) L a.exec.a.1.1 j₁
  entry₂ : RootEntry (tree 2) L a.exec.b.1.1 j₂
  last : Task 2 (prefixReader r j₂ entry₂.successor) d a.exec.b a.exec.last
    (a.exec.finalWeight a.weight) (terminalPoly a.exec.poly) a.exec.request
  middle : Task 1 (prefixReader r j₁ entry₁.successor) d a.exec.a a.exec.middle.block
    (a.exec.middleWeight a.weight) (a.exec.middle.result 1 2 (d.message 2 a.exec.last)) a.exec.middle.request
  first : Task 0 (prefixReader r j₀ entry₀.successor) d a.start a.exec.first.block
    a.weight (a.exec.first.result 0 1 (d.message 1 a.exec.middle.block)) a.exec.first.request
  mix₁ : ∃ p : Plan, (book p L).failed = false ∧
    (groupSeg a.exec.middle.groupStart a.exec.j).Assigned L p (9+(tree 1).draws)
      (a.exec.middle.event 1 2 (d.message 2 a.exec.last) (a.exec.middleWeight a.weight))
  mix₀ : ∃ p : Plan, (book p L).failed = false ∧
    (groupSeg a.exec.first.groupStart a.exec.i).Assigned L p (9+(tree 0).draws)
      (a.exec.first.event 0 1 (d.message 1 a.exec.middle.block) a.weight)

def layers := XIR.seq (body 2) (.seq (nextLayer 1) (nextLayer 0))

theorem Scheduled.run {j₀ j₁ j₂ : Fin L.length} (sched : Scheduled a r d j₀ j₁ j₂)
    (valid : a.Valid L π) (cut : r.cutoff = L.length-1) (hp : π.size < 2^64)
    (s : St) (inv : X.Inv s.M) (ready : Start 2 r a.exec s.M) :
    Obtained d 0 a.start a.exec.first.block a.weight (semXIR (crTape c π L) layers s) := by
  let I := crTape c π L
  let t₂ := semXIR I (body 2) s
  let t₁ := semXIR I (nextLayer 1) t₂
  let t₀ := semXIR I (nextLayer 0) t₁
  obtain ⟨p₁,h₁,m₁⟩ := sched.mix₁
  obtain ⟨p₀,h₀,m₀⟩ := sched.mix₀
  have bound (j : Fin L.length) (hj : j.val+1 < L.length) : j.val < r.cutoff := by omega
  apply valid.run.cascade d (front_ignores _ _) valid.projected valid.clean p₁ p₀ h₁ h₀ m₁ m₀
    t₂ t₁ t₀ (fun k t => Carry k.val k.val r a.exec t.M)
  · intro settled
    exact Cascade.last valid.layout.root₂ valid.layout.high₂ sched.entry₂
      (bound _ sched.entry₂.successor) sched.last settled s inv ready
  · rintro ⟨got,carry⟩ settled
    exact early (l := 2) (k := 1) (v := a.exec.a) rfl a.exec.middle (d.message 2 a.exec.last)
      valid.layout.root₁ valid.layout.high₁ sched.entry₁ (bound _ sched.entry₁.successor)
      (fun _ x => x.middle) sched.middle settled t₂ got.1 carry got.2.1 got.2.2.2 hp
  · rintro ⟨got,carry⟩ settled
    exact (early (l := 1) (k := 0) (v := a.start) rfl a.exec.first (d.message 1 a.exec.middle.block)
      valid.layout.root₀ valid.layout.high₀ sched.entry₀ (bound _ sched.entry₀.successor)
      (fun _ x => x.first) sched.first settled t₁ got.1 carry got.2.1 got.2.2.2 hp).1

end
end Packed674.Machine.Cascade

import PackedFunded
import PackedExtCascadeTerminal

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

open Lvm6.CombinedCert Cascade
namespace Packet
variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys}
    {vk c : Digest} {extra : Extras}


def HiddenOK (k : Fin 3) (pre L : Log) (root : Digest) (u : Assignment keys)
    (b : Block) (P : E2[X]) :=
  ((sites k pre root (coordinates u k) b.challenges P).filter fun j =>
    ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k)

structure Openings (e : Roots a L) (extra : Extras) : Prop where
  last : Bound L 2 a.exec.b.1.1 a.exec.request (e.pre 2) extra
  middle : Bound L 1 a.exec.a.1.1 a.exec.middle.request (e.pre 1) extra
  first : Bound L 0 a.initial.1 a.exec.first.request (e.pre 0) extra

structure Visible (e : Roots a L) (u : Assignment keys) : Prop where
  last : HiddenOK 2 (e.pre 2) L a.exec.b.1.1 u a.exec.last (terminalPoly a.exec.poly)
  middle : HiddenOK 1 (e.pre 1) L a.exec.a.1.1 u a.exec.middle.block
    (a.exec.middle.result 1 2 ((e.inputs u).message 2 a.exec.last))
  first : HiddenOK 0 (e.pre 0) L a.initial.1 u a.exec.first.block
    (a.exec.first.result 0 1 ((e.inputs u).message 1 a.exec.middle.block))

variable {k : Fin 3} {v : Wire.State} {b : Block} {W : Weight} {P : E2[X]} {req : Request}

theorem Paid.task (h : Paid a L π vk c u extra) (e : Roots a L)
    (f : Funded L k v b W P req (e.pre k) u extra)
    (bd : Bound L k v.1.1 req (e.pre k) extra)
    (vis : HiddenOK k (e.pre k) L v.1.1 u b P)
    (r : Reader c π L) (succ : (e.index k).val+1 < L.length)
    (root : a.roots k = v.1.1) :
    Task k (prefixReader r (e.index k) succ) (e.inputs u) v b W P req := by
  refine task_of_assignments k _ _ _ _ _ _ _ ?_ (h.points k) (h.good k).2 _
    bd.small _ (primary u) h.live ?_ vis f.each
  · change rowsBefore L k _ (a.roots k) = rowsBefore L k _ v.1.1
    rw [root]
    rfl
  · intro poly last ps z out anchor draw len ev
    refine ⟨f.drawn,?_⟩
    intro j mem miss row op
    obtain ⟨early,clear⟩ := bd.paths anchor draw len j mem miss row op
    exact ⟨early,clear.clear⟩

end Packet
end
end Packed674.Machine

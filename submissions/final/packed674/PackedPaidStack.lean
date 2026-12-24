import PackedPaidTask
import PackedBEEPPureStack

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

open Lvm6.CombinedCert Cascade
namespace Packet
variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys}
    {vk c : Digest} {extra : Extras}


variable {k : Fin 3} {v : Wire.State} {b : Block} {W : Weight} {P : E2[X]} {req : Request}

theorem Paid.recover (h : Paid a L π vk c u extra) (e : Roots a L)
    (f : Funded L k v b W P req (e.pre k) u extra)
    (bd : Bound L k v.1.1 req (e.pre k) extra)
    (root : a.roots k = v.1.1) :
    PureRecover (e.inputs u) L k v b W P req := by
  refine pure_layer _ ?_ h.valid.clean (h.points k) (h.good k).2 extra bd.small
    (policies (packedPolicies extra) u) (primary u) (fun i => (h.live i).live) f.drawn ?_ f.each
  · change rowsBefore L k _ (a.roots k) = pureData k (e.pre k) v.1.1
    rw [root]
    rfl
  · intro poly last ps z out anchor draw len ev j mem miss row op
    obtain ⟨early,clear⟩ := bd.paths anchor draw len j mem miss row op
    exact clear.row early

theorem Paid.holds (h : Paid a L π vk c u extra) (e : Roots a L) (bd : Openings e extra) :
    Ring.Claim.Holds 21 a.cl.dec
      (fun v => stackOf (stackPacked ((e.inputs u).message 0 a.exec.first.block)) (bitsToNat v)) :=
  h.pure_holds e (h.recover e (h.last e) bd.last rfl)
    (h.recover e (h.middle e) bd.middle rfl) (h.recover e (h.first e) bd.first rfl)

end Packet
end
end Packed674.Machine

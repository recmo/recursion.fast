import PackedBEEPSwitchRoute
import PackedBEEPMiddleWeight

namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys} {d : Digest} {j : Fin L.length}
    {reader : Nat}

attribute [local irreducible] Early.event Early.result rowsBefore BEEP.select groupSeg

theorem Valid.middle_assigned (h : a.Valid L π) (r : Routing u) (i : Fin (maskLimit u))
    (post : r.mix 1 = laterMix u 0 1 firstWeightAt) (first : PointsOK u L 0)
    (entry : RootEntry (tree 1) L a.exec.a.1.1 j) (cut : reader = j.val+1) :
    (groupSeg a.exec.first.groupStart a.exec.i).Assigned L (Machine.schedule (demands (r.issue i)))
      (9+(tree 0).draws) (a.exec.first.event 0 1
        (BEEP.select (coordinates u 1) (rowsBefore L 1 reader a.exec.a.1.1) a.exec.a.1.2.toList) a.weight) := by
  refine switch_assigned h.clean h.ver r i firstWeightAt a.weight post h.run.first h.run.middleSeed
    (by decide) h.hist.left.beforeDraw h.hist.left.draw h.hist.left.group entry cut ?_
  exact fun _ tr hist => h.middle_input tr (by decide) hist first

theorem Valid.last_assigned (h : a.Valid L π) (r : Routing u) (i : Fin (maskLimit u))
    (post : r.mix 2 = laterMix u 1 2 (middleWeightAt u)) (first : PointsOK u L 0)
    (middle : PointsOK u L 1)
    (entry : RootEntry (tree 2) L a.exec.b.1.1 j) (cut : reader = j.val+1) :
    (groupSeg a.exec.middle.groupStart a.exec.j).Assigned L (Machine.schedule (demands (r.issue i)))
      (9+(tree 1).draws) (a.exec.middle.event 1 2
        (BEEP.select (coordinates u 2) (rowsBefore L 2 reader a.exec.b.1.1) a.exec.b.1.2.toList)
        (a.exec.middleWeight a.weight)) := by
  refine switch_assigned h.clean h.ver r i (middleWeightAt u) (a.exec.middleWeight a.weight)
    post h.run.middle h.run.lastSeed (by decide) h.hist.right.beforeDraw h.hist.right.draw
    h.hist.right.group entry cut ?_
  exact fun _ tr hist => h.last_input tr (by decide) hist first middle

end
end Packed674.Machine.Packet

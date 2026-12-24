import PackedBEEPEarlyDraw

namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys}
    {j j' : Fin L.length} {stmt : Digest} {reader : Nat}

attribute [local irreducible] PositionsAssigned BEEP.select rowsBefore coordinates Early.result

theorem Valid.draw₀ (h : a.Valid L π) (r : Routing u) (i : Fin (maskLimit u))
    (extra : Extras) (post : r.draw = drawPlan u extra)
    (entry : RootEntry (tree 0) L a.initial.1 j)
    (entry' : RootEntry (tree 1) L a.exec.a.1.1 j') (cut : reader = j'.val+1) :
    PositionsAssigned 0 L a.exec.first.request (Machine.schedule (demands (r.issue i))) (L.take (j.val+1))
      a.initial.1 (coordinates u 0) a.exec.first.block.challenges
      (a.exec.first.result 0 1 (BEEP.select (coordinates u 1) (rowsBefore L 1 reader a.exec.a.1.1)
        a.exec.a.1.2.toList)) extra := by
  have seed : Seeded L 0 a.initial {pi := π,st := a.st,k := Front.packedSize} a.u :=
    ⟨⟨h.seed,h.anchored⟩⟩
  exact early_positions_assigned (k := 0) (l := 1) h.clean h.ver r i extra
    (by rw [post]; rfl) (by decide) (by decide) seed h.before entry h.hist.cs₀ h.run.first
    h.run.middleSeed h.hist.left.beforeDraw h.hist.left.draw h.hist.left.draw entry' cut

theorem Valid.draw₁ (h : a.Valid L π) (r : Routing u) (i : Fin (maskLimit u))
    (extra : Extras) (post : r.draw = drawPlan u extra)
    (entry : RootEntry (tree 1) L a.exec.a.1.1 j)
    (entry' : RootEntry (tree 2) L a.exec.b.1.1 j') (cut : reader = j'.val+1) :
    PositionsAssigned 1 L a.exec.middle.request (Machine.schedule (demands (r.issue i))) (L.take (j.val+1))
      a.exec.a.1.1 (coordinates u 1) a.exec.middle.block.challenges
      (a.exec.middle.result 1 2 (BEEP.select (coordinates u 2) (rowsBefore L 2 reader a.exec.b.1.1)
        a.exec.b.1.2.toList)) extra := by
  obtain ⟨_,_,_,_,seed,_⟩ := h.run.middleSeed
  exact early_positions_assigned (k := 1) (l := 2) h.clean h.ver r i extra
    (by rw [post]; rfl) (by decide) (by decide) seed h.hist.left.beforeDraw entry h.hist.cs₁ h.run.middle
    h.run.lastSeed h.hist.right.beforeDraw h.hist.right.draw h.hist.right.draw entry' cut

theorem Valid.draw₂ (h : a.Valid L π) (r : Routing u) (i : Fin (maskLimit u))
    (extra : Extras) (post : r.draw = drawPlan u extra) (entry : RootEntry (tree 2) L a.exec.b.1.1 j) :
    PositionsAssigned 2 L a.exec.request (Machine.schedule (demands (r.issue i))) (L.take (j.val+1))
      a.exec.b.1.1 (coordinates u 2) a.exec.last.challenges (terminalPoly a.exec.poly) extra := by
  obtain ⟨_,_,_,_,seed,_⟩ := h.run.lastSeed
  obtain ⟨t,dh,poly⟩ := final_draw_history h.view h.run.last h.hist.last h.ver
  refine dh.assigned h.clean r i extra terminalPolyAt (by rw [post]; rfl)
    seed h.hist.right.beforeDraw entry h.hist.cs₂ _ ?_
  intro pre tail eq hist
  rw [terminalPolyAt,poly]
  rfl

end
end Packed674.Machine.Packet

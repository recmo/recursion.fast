import PackedBEEPDrawPoly

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L : Log} {v π : Proof} {k l : Fin 3} {u : Assignment keys}
    {st z : Wire.State} {c w start finish : Wire.Cursor} {j j' : Fin L.length} {e : Early}

attribute [local irreducible] PositionsAssigned BEEP.select rowsBefore coordinates Early.result
theorem early_positions_assigned (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (r : Routing u) (i : Fin (maskLimit u)) (extra : Extras)
    (post : r.draw k = drawTest k (coordinates u k) extra (earlyPolyAt k l (coordinates u l)))
    (ne : k ≠ 2) (late : seedIndex l+30 < drawIndex k)
    (seed : Seeded L k st.1 c w) (a : At L v (seedIndex k+30) w.st)
    (entry : RootEntry (tree k) L st.1.1 j)
    (cap : Captured L v (blockIndex k) e.block.challenges)
    (run : EarlyRun L k st z start finish e) {q : ByteArray} (seed' : e.Seeds L k l st z start q)
    (b : At L v (seedIndex l+30) e.request.cursor.st)
    (d : At L v (seedIndex l+30+1) e.request.state)
    (draw : At L v (drawIndex k) e.request.state)
    (entry' : RootEntry (tree l) L z.1.1 j')
    {reader : Nat} (cut : reader = j'.val+1) :
    PositionsAssigned k L e.request (Machine.schedule (demands (r.issue i))) (L.take (j.val+1))
      st.1.1 (coordinates u k) e.block.challenges
      (e.result k l (BEEP.select (coordinates u l) (rowsBefore L l reader z.1.1) z.1.2.toList)) extra := by
  obtain ⟨t,h⟩ := early_draw_history ne draw ver
  refine h.assigned clean r i extra _ post seed a entry cap _ ?_
  intro pre tail eq hist
  obtain ⟨s,tr⟩ := h.past
  rw [drawPast,drawSpan,ite_eq_right ne,ite_eq_right ne] at tr
  exact tr.earlyPolyAt clean late seed' run.auth b d entry' cut _ eq hist

end
end Packed674.Machine.Chain

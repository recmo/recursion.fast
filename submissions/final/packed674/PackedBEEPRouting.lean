import PackedBEEPFoldHistory

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Chain PackedTable Table
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

variable {L : Log} {v : Proof} {k : Fin 3} {b : Block} {c z : Wire.Cursor}
    {ss : Array Packed674.Sample} {u : Assignment keys}

theorem Routing.rounds (r : Routing u) (i : Fin (maskLimit u))
    (clean : ¬FullBad L) (a : At L v (blockIndex k) c.st)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (empty : c.pending = .empty) (layout : b.Layout L c z ss)
    (state : LayerState (coordinates u k) 4)
    (base : Base (coordinates u k)) (feed : r.feed k = seedFeed (coordinates u k) (seedIndex k) base)
    (samples : ∀ t, Trail L v t (blockIndex k) c.st → (samplesAt t (seedIndex k)).toList = b.first.data.cs)
    (fixed : ∀ t, Trail L v t (blockIndex k) c.st → ∀ pre tail, L = pre ++ tail →
      History pre b.first.segment.query t → base pre b.first.segment.query t = state) :
    RoundsAssigned (coordinates u k) L (Machine.schedule (demands (r.issue i))) state b := by
  obtain ⟨t,hist,tr⟩ := a.fold_history ver empty layout
  refine rounds_assigned _ clean empty layout hist (f := r.feed k) ?_ ?_
  · rw [tr.len]
    exact r.posts i k
  · rw [feed]
    exact seedFeed_reads _ _ (samples t tr) (fixed t tr)

end
end Packed674.Machine

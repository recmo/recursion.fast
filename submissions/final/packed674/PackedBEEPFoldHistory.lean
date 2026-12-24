import PackedBEEPSeedOffsets

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {p : Nat} {s : Digest} {v : Proof}
    {k : Fin 3} {b : Block} {c u : Wire.Cursor} {ss : Array Packed674.Sample}

theorem At.trail_for (a : At L v p s) (hp : 2 ≤ p)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (buf : ByteArray) (cap : (digestBytes s ++ buf).size ≤ queryCap) :
    ∃ t, History L (digestBytes s ++ buf) t ∧ Trail L v t p s := by
  obtain ⟨t,h,tr⟩ := a.trail ver
  have two : 2 ≤ t.length := tr.len.symm ▸ hp
  refine ⟨t,?_,tr⟩
  rw [target,ite_eq_right a.pos.ne'] at h
  generalize eq : digestBytes s ++ piece v (span p) = q at h
  cases h with
  | start => simp at two
  | next past mem _ =>
    rw [(previous_eq eq).1] at cap ⊢
    exact .next past mem cap

theorem At.fold_history (a : At L v (blockIndex k) c.st)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (empty : c.pending = .empty) (layout : b.Layout L c u ss) :
    ∃ t, History L b.first.segment.query t ∧ Trail L v t (blockIndex k) c.st := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := layout
  obtain ⟨x,n,hx,hn,e,_⟩ := h.payload
  rw [e,empty,ByteArray.empty_append]
  apply a.trail_for (by fin_cases k <;> decide) ver
  rw [ByteArray.size_append,ByteArray.size_append,hx,hn,
    show (digestBytes c.st).size = 32 from c.st.size_toArray]
  decide

end
end Packed674.Machine.Chain

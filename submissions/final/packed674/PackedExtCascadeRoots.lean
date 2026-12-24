import PackedHistoryPacket

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.Balanced BEEP Layer Wire
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {L : Log} {π v : Proof} {a : Packet} {p : Nat} {s : Digest}

theorem Chain.At.anchored (h : Chain.At L v (p+1) s) (hp : 0 < p)
    (ver : (Chain.piece v (Chain.span 1)).data.getD 7 0 = 3) : Anchored L s := by
  obtain ⟨d,prev,mem⟩ := h.prev
  have a : Chain.At L v p d := ⟨h.unique,hp,prev⟩
  obtain ⟨_,hist,_⟩ := a.history ver
  exact ⟨_,hist.chain,mem⟩

namespace Cascade
variable {k l : Fin 3} {st z : Wire.State} {b : Block} {c t : Cursor} {ss : Array Packed674.Sample}
    {y : FE2} {poly : Array FE2} {rows : Array Packed674.Sample} {req : Request}

theorem checked (f : Folded L k st c t b ss y) (anchor : Anchored L c.st)
    (auth : Auth L k st.1.1 b poly rows req) :
    Wire.Checked L (tree k) st.1.1 b.challenges poly := by
  obtain ⟨_,_,_,_,four,prices⟩ := folds_run f.run anchor
  obtain ⟨ps,last,u,a,h,len,ev⟩ := auth.draw
  exact ⟨four,prices,_,_,ps,last,u,rows,a,h,len,ev⟩

theorem frozen {e : Early} {q : ByteArray} (h : e.Seeds L k l st z c q)
    (anchor : Anchored L c.st) (clean : ¬FullBad L) :
    ∃ i, FrozenRoot (tree l) L z.1.1 i := by
  obtain ⟨u,v,fold,read,seed,_⟩ := h
  obtain ⟨_,_,_,empty,_⟩ := folds_run fold.run anchor
  obtain ⟨_,_,size,rfl⟩ := take_ok read
  exact frozen_seed seed.source.1 seed.source.2 clean (by rw [ByteArray.size_append,empty,size]; decide)

end Cascade

theorem Packet.Valid.root_entries (h : a.Valid L π) :
    ∃ j₀ j₁ j₂, RootEntry (tree 0) L a.initial.1 j₀ ∧ RootEntry (tree 1) L a.exec.a.1.1 j₁ ∧
      RootEntry (tree 2) L a.exec.b.1.1 j₂ := by
  have av := h.hist.first.state.anchored (by decide) h.ver
  have ai := h.hist.middle.state.anchored (by decide) h.ver
  have aj := h.hist.last.state.anchored (by decide) h.ver
  obtain ⟨_,s₀⟩ := frozen_seed h.seed h.anchored h.clean (by change 0+72 ≤ queryCap; decide)
  obtain ⟨_,s₁⟩ := Cascade.frozen h.run.middleSeed av h.clean
  obtain ⟨_,s₂⟩ := Cascade.frozen h.run.lastSeed ai h.clean
  obtain ⟨_,_,f₀,_⟩ := h.run.first.fold
  obtain ⟨_,_,f₁,_⟩ := h.run.middle.fold
  obtain ⟨_,_,f₂⟩ := h.run.last.fold
  obtain ⟨_,auth⟩ := h.run.last.auth
  obtain ⟨j₀,e₀,_⟩ := root_entry (Cascade.checked f₀ av h.run.first.auth) s₀ h.clean
  obtain ⟨j₁,e₁,_⟩ := root_entry (Cascade.checked f₁ ai h.run.middle.auth) s₁ h.clean
  obtain ⟨j₂,e₂,_⟩ := root_entry (Cascade.checked f₂ aj auth) s₂ h.clean
  exact ⟨j₀,j₁,j₂,e₀,e₁,e₂⟩

end Packed674.Machine

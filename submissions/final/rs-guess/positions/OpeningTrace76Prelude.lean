import OpeningTrace76Slots

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.V Packed674 Packed674.Wire BEEP
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {c w : Cursor} {p : PrefixData} {stmt : Digest} {pi : Proof}
    {s : Initial.Data}

theorem first_suffix {v : Proof} (st : Digest) (ds : Array Digest) (last : Digest)
    (size : ¬v.size < Initial.table+3) :
    let q := Initial.question v st
    win q (q.size-40) = (Initial.build v ds last).cap := by
  let cap := Initial.root v
  let n := Trial.bytes 8 (Initial.nonce v)
  have hc : cap.size = 32 := by
    unfold cap Initial.root
    unfold Initial.table Initial.frontEnd at size
    rw [ByteArray.size_extract]
    unfold Initial.frontEnd
    omega
  have hn : n.size = 8 := by simp [n,Trial.bytes,ByteArray.size]
  have root : (Initial.build v ds last).cap.toList = cap.data.toList := by
    simp only [Initial.build]
    unfold cap at *
    generalize Initial.root v = x at hc ⊢
    apply List.ext_getElem
    · simp [show x.data.size = 32 from hc]
    intro i hi hj
    have hl : i < x.size := by simpa using hj
    simp only [Vector.getElem_toList,Vector.getElem_ofFn]
    exact getElem!_pos x i hl
  change win (digestBytes st ++ cap ++ n) ((digestBytes st ++ cap ++ n).size-40) = _
  rw [ByteArray.append_assoc,ByteArray.size_append,ByteArray.size_append,hc,hn,
    show (digestBytes st).size + (32+8) - 40 = (digestBytes st).data.toList.length by simp]
  unfold win FS.qb
  rw [ByteArray.data_append,Array.toList_append,List.drop_left,ByteArray.data_append,
    Array.toList_append,← root,Scheme.dg_toList_append]

theorem first_track (hp : Initial.recover stmt pi L = some (p,s)) :
    ∃ t, t.length = 37 ∧ Track L t s.state ∧ SeedSlot .first t s.cap := by
  obtain ⟨u,len,start,size⟩ := recovered_anchor hp
  obtain ⟨seg,eq,_,fin,out,_⟩ := recovered_seed hp
  obtain ⟨i,key,_,window⟩ := Auth.initial_entry hp
  rw [key,← eq] at window
  have hist : History L seg.query u := by
    have cap := window.1
    rw [eq,Initial.question,ByteArray.append_assoc] at cap ⊢
    exact start.atQuery cap
  have read : win seg.query (seg.query.size-40) = s.cap := by
    rw [eq,congrArg Initial.Data.cap out]
    exact first_suffix _ _ _ size
  refine ⟨_,?_,hist.finish fin,⟨seg.query,seg.draw 0,?_,read,window⟩⟩
  · rw [trail_length,len]
  · rw [show seedIndex .first = u.length from len.symm]
    exact trail_slot

theorem grid_track {f : ByteArray} {a z : NS} {ws : List Nat}
    (tr : Grid.Trace L f a z ws) (start : Track L t a.st) :
    ∃ u, Adds t u (ws.count 0) ∧ Track L u z.st := by
  induction tr generalizing t with
  | nil => exact ⟨t,Adds.refl _,start⟩
  | rd nz _ _ ih => simpa [nz] using ih start
  | draw cap mem _ ih =>
    obtain ⟨u,g,h⟩ := ih (start.step cap mem)
    refine ⟨u,?_,h⟩
    simpa [Nat.add_comm] using (Adds.step _ _).trans g

theorem group_track {price : Nat} {x : FE2} (run : Success L (group price) c x w)
    (start : Track L t c.st) (small : c.pending.size ≤ 8192) :
    ∃ u, Adds t u 1 ∧ Track L u w.st ∧ w.pending = .empty := by
  obtain ⟨_,mem,_,_,_,_,empty⟩ := group_ok run
  have cap : (digestBytes c.st ++ (c.pending ++ c.pi.extract c.k (c.k+8))).size ≤ queryCap := by
    rw [ByteArray.size_append,ByteArray.size_append,ByteArray.size_extract,
      show (digestBytes c.st).size = 32 from c.st.size_toArray]
    unfold queryCap
    omega
  exact ⟨_,Adds.step _ _,start.step cap mem,empty⟩

theorem lambda_track {o : Transport.Opening} {f ans : ByteArray} {z : NS} {x : FE2}
    (hp : Initial.recover stmt pi L = some (p,s))
    (tr : Grid.Trace L f (Transcript.start s) z (Columns14.Internal.schedule.flatMap Grid.atoms))
    (read : Success L (takeBytes 48) (initialCursor o z.st) ans c)
    (run : Success L (group 4) c x w) :
    ∃ t, t.length = blockIndex .first ∧ Track L t w.st ∧ w.pending = .empty ∧ SeedSlot .first t s.cap := by
  obtain ⟨u,len,start,slot⟩ := first_track hp
  obtain ⟨v,g,grid⟩ := grid_track tr start
  obtain ⟨_,_,sz,rfl⟩ := take_ok read
  obtain ⟨t,h,endTrack,empty⟩ := group_track run grid (by
    simp only [initialCursor,ByteArray.empty_append,sz]; decide)
  refine ⟨t,?_,endTrack,empty,slot.next (g.trans h)⟩
  rw [h.len,g.len,len]
  rfl

end
end Trial.Entry.Opening.Trace.Route

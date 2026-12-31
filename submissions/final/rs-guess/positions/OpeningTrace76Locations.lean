import OpeningTrace76SeedRoute

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674 Packed674.Wire BEEP Columns14.Reader
open Opening76Domain (SeedPlace)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000

variable {L t : Log} {stmt : Digest} {pi : Proof} {p : PrefixData}
    {s : Initial.Data} {q : ByteArray} {c w : Cursor} {l : Layer}

theorem first_place (hp : Initial.recover stmt pi L = some (p,s)) :
    SeedPlace L .first s.cap (Initial.question (pi.extract 0 (pi.size-59)) p.state) := by
  obtain ⟨u,len,start,size⟩ := recovered_anchor hp
  obtain ⟨seg,eq,_,fin,out,_⟩ := recovered_seed hp
  obtain ⟨i,key,_,window⟩ := Auth.initial_entry hp
  rw [key] at window
  refine ⟨⟨u,?_,len⟩,?_,?_,window⟩
  · have cap := window.1
    rw [Initial.question,ByteArray.append_assoc] at cap ⊢
    exact start.atQuery cap
  · simp only [Initial.question,Initial.root,ByteArray.size_append,ByteArray.size_extract,
      show (digestBytes p.state).size = 32 from p.state.size_toArray,
      show ∀ x, (Trial.bytes 8 x).size = 8 by intro x; simp [Trial.bytes,ByteArray.size]]
    unfold Initial.table Initial.frontEnd at *
    rw [ByteArray.size_extract] at size
    omega
  · rw [congrArg Initial.Data.cap out]
    exact first_suffix _ _ _ size

theorem next_place {a z : PartialOpening} {cs : Pairs} (ne : l ≠ .last)
    (h : Early L l a c z w cs) (ready : Ready L l a c) :
    ∃ seg : Segment 30, seg.Observed L (Opening.seedPrice (nextLayer l)) ∧
      SeedPlace L (nextLayer l) z.next.1 seg.query ∧
      ∀ i, fullRead z.next.2.toList (fullProbes seg.fields i) := by
  obtain ⟨ss,y,b,high,v,initial,f,d,e,size,out,r,scalar,fold,read,_,seed,adv,rows,grouped,eq⟩ := h
  obtain ⟨t,len,start,empty,slot⟩ := ready.tracked
  obtain ⟨u,g,endFold,emp,pairs⟩ := block_track fold start len empty
  have n : u.length = seedIndex (nextLayer l) := by
    rw [g.len,len]
    cases l <;> first | contradiction | rfl
  obtain ⟨_,_,sz,rfl⟩ := take_ok read
  obtain ⟨fit,root,_⟩ := later_size seed
  obtain ⟨seg,obs,key,fin,samples,probes⟩ := later seed
  have pending : (b.pending ++ high).size = 64 := by rw [emp,ByteArray.empty_append,sz]
  let v : Cursor := {b with k := b.k+64,pending := b.pending ++ high}
  have length : (Wire.seedQuery v).size = 136 := by
    change v.k+40 ≤ v.pi.size at fit
    simp only [Wire.seedQuery,ByteArray.size_append,ByteArray.size_extract,
      show (digestBytes v.st).size = 32 from v.st.size_toArray,
      show v.pending.size = 64 from pending]
    omega
  have cap : (Wire.seedQuery v).size ≤ queryCap := by rw [length]; decide
  rw [eq]
  refine ⟨seg,obs,⟨⟨u,?_,n⟩,?_,?_,?_⟩,probes⟩
  · rw [key]; exact endFold.atQuery cap
  · rw [key,length]
  · change _ = initial.1
    rw [key,root,seed_suffix v fit]
  · change InWins initial.1 _
    rw [key,root]
    exact seed_window v fit cap

end
end Trial.Entry.Opening.Trace.Route

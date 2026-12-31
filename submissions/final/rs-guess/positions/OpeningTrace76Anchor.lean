import OpeningTrace76Track

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

variable {L t : Log} {stmt : Digest} {pi : Proof} {p : PrefixData}

theorem first_mem {q : ByteArray} {d : Digest} (h : firstAnswer L q = some d) : (q,d) ∈ L := by
  unfold firstAnswer at h
  cases eq : L.find? (fun e => decide (e.1 = q)) with
  | none => simp [eq] at h
  | some e =>
    obtain ⟨r,a⟩ := e
    have mem := List.mem_of_find?_eq_some eq
    have key := List.find?_some eq
    simp [eq] at h
    simp at key
    rwa [← key,← h]

theorem version (wire : ByteArray) : (Entry.seed true stmt wire).data.getD 7 0 = 54 := by
  let h := "WHIR-P76-R14".toUTF8
  have eq (b : ByteArray) : (h ++ b).data.getD 7 0 = 54 := by
    rw [Array.getD_eq_getD_getElem?,ByteArray.data_append,
      Array.getElem?_append_left (show 7 < h.data.size by decide)]
    decide
  simp only [Entry.seed,ite_true,ByteArray.append_assoc]
  exact eq _

theorem boundVersion (wire : ByteArray) (a b : Array Nat) :
    (Entry.boundSeed true stmt wire a b).data.getD 7 0 = 54 := by
  let h := "WHIR-P76-R14".toUTF8
  have eq (b : ByteArray) : (h ++ b).data.getD 7 0 = 54 := by
    rw [Array.getD_eq_getD_getElem?,ByteArray.data_append,
      Array.getElem?_append_left (show 7 < h.data.size by decide)]
    decide
  simp only [Entry.boundSeed,bindEnds,Entry.seed,ite_true,ByteArray.append_assoc]
  exact eq _

theorem anchor_slot (hp : recoverPrefix true stmt pi L = some p) :
    ∃ (t : Log) (d : Digest), t.length = 2 ∧ Track L t p.state ∧
      Slot t 1 (digestBytes d ++ Entry.boundSeed true stmt (pi.extract (pi.size-59) pi.size)
        p.left p.right) p.state := by
  unfold recoverPrefix at hp
  simp only [bind,Option.bind_eq_some_iff] at hp
  obtain ⟨_,guarded,x,_,y,_,d,hd,s,hs,eq⟩ := hp
  cases eq
  let wire := pi.extract (pi.size-59) pi.size
  have len : wire.size = 59 := by
    unfold guard at guarded
    split at guarded
    next valid => exact valid.1
    next => cases guarded
  let hdr := Entry.boundSeed true stmt wire x.toArray y.toArray
  have size : (digestBytes d ++ hdr).size ≤ queryCap := by
    unfold hdr
    rw [boundSeed_size _ _ _ _ len]
    decide
  have h : History L (digestBytes d ++ hdr) [(q0Q,d)] :=
    .start (first_mem hd) (boundVersion wire _ _) size
  exact ⟨_,d,rfl,h.step (first_mem hs),Slot.head _ _ [(q0Q,d)]⟩

theorem anchor (hp : recoverPrefix true stmt pi L = some p) :
    ∃ t, t.length = 2 ∧ Track L t p.state := by
  obtain ⟨t,_,len,tr,_⟩ := anchor_slot hp
  exact ⟨t,len,tr⟩

theorem recovered_anchor {s : Initial.Data}
    (hp : Initial.recover stmt pi L = some (p,s)) :
    ∃ t, t.length = 2 ∧ Track L t p.state ∧ ¬(pi.extract 0 (pi.size-59)).size < Initial.table+3 := by
  unfold Initial.recover at hp
  simp only [bind,Option.bind_eq_some_iff] at hp
  obtain ⟨p',hr,s',hb,rest⟩ := hp
  cases s' with
  | none => cases rest
  | some s' =>
    change some (p',s') = some (p,s) at rest
    cases rest
    obtain ⟨t,len,h⟩ := anchor hr
    refine ⟨t,len,h,?_⟩
    unfold Initial.block at hb
    split at hb
    · cases hb
    · assumption

end Trial.Entry.Opening.Trace.Route

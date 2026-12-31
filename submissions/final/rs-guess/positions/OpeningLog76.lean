import Opening76
import PackedBundle0359

namespace Trial.Entry.Opening
open RecursionFast Lvm Packed674 Packed674.Wire Packed674.Columns14
open Packed674.Columns14.Reader (tailPoly)
open Packed674.BEEP.Grid (atoms)
open Packed674.Columns14.Internal (schedule logicalSize)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

theorem schedule_ok :
    schedule.all Packed674.Front.simple = true ∧
    ((schedule.flatMap atoms).filter (· == 0)).length = 120 ∧
    (schedule.flatMap atoms).sum + 120 = logicalSize := by decide +kernel

theorem accepted {capture : Capture} {vk c : Digest} {pi : Proof} {L : Log}
    (ok : (terminal true (reader capture) vk c pi).runLog L = some true) :
    let w := pi.extract 0 (pi.size-59)
    ∃ o p s f t target check, Transport.decode w = some o ∧
      Initial.recover c pi L = some (p,s) ∧ p.left.size = 7 ∧ p.right.size = 4 ∧
      Transcript.front vk c w = some f ∧
      Packed674.BEEP.Grid.Trace L f (Transcript.start s) t (schedule.flatMap atoms) ∧
      t.off = logicalSize ∧ t.buf.isEmpty = true ∧
      Packed674.Layer.little (digestBytes t.st) 16 8 < 1350901668993603 ∧
      capture vk c p.left p.right f t = some (target,check) ∧
      (run o s t.st target check).runLog L = some true := by
  obtain ⟨o,p,s,f,ho,hp,ha,hb,hf,h⟩ := Transport.decoded ok
  obtain ⟨t,ht,tr⟩ := Packed674.BEEP.Grid.walk_runs (L := L) (raw := f)
    schedule schedule_ok.1 _ _ h
  unfold Transcript.finish at ht
  split at ht
  · rename_i good
    unfold after at ht
    split at ht
    · simp [OProg.runLog] at ht
    · rename_i target check hc
      exact ⟨o,p,s,f,t,target,check,ho,hp,ha,hb,hf,tr,good.1,good.2.1,good.2.2,hc,ht⟩
  · simp [OProg.runLog] at ht

theorem rows_ok {v : Pending} {c : Cursor} {d : Digest} {check : Equation → Bool} {L : Log}
    (ok : (rows v c d check).runLog L = some true) :
    ∃ result stop, ((trialRows .last v.root v.cs (tailPoly v.high)).run.run
      {c with st := d, pending := .empty}).runLog L = some (some result,stop) ∧
      stop.k = Transport.paths ∧ stop.path = stop.pi.size ∧ check v.eq = true := by
  rw [rows,Lvm6.CompactB.OProg.runLog_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨a,stop⟩,h,g⟩ := ok
  cases a with
  | none => simp [OProg.runLog] at g
  | some a =>
    simp [OProg.runLog] at g
    exact ⟨a,stop,h,g.1.1,g.1.2,g.2⟩

theorem committed {o : Transport.Opening} {s : Initial.Data} {st : Digest} {target : FE2}
    {check : Equation → Bool} {L : Log}
    (ok : (run o s st target check).runLog L = some true) :
    ∃ v c d, ((prepare target (s.cap,s.samples)).run.run (initialCursor o st)).runLog L =
        some (some v,c) ∧
      v.high.size = 1616 ∧ v.samples.size = 9 ∧ highBlock v.high 1552 = true ∧
      (∀ a ∈ v.samples, terminalCheck a (tailPoly v.high) = true) ∧
      (digestBytes c.st ++ v.high,d) ∈ L ∧ digestBytes d = o.tag ∧
      (rows v c d check).runLog L = some true ∧ check v.eq = true := by
  rw [run,Lvm6.CompactB.OProg.runLog_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨a,c⟩,h,g⟩ := ok
  cases a with
  | none => simp [OProg.runLog] at g
  | some v =>
    change (commit o.tag v c check).runLog L = some true at g
    unfold commit at g
    split at g
    · rename_i hv
      rw [Lvm6.CompactB.OProg.runLog_bind,Option.bind_eq_some_iff] at g
      obtain ⟨tag,hq,hr⟩ := g
      cases tag with
      | none => simp [OProg.runLog] at hr
      | some d =>
        obtain ⟨mem,_,same⟩ := Packed674.Columns14.Trial.taggedQuery_log hq
        change (rows v c d check).runLog L = some true at hr
        obtain ⟨_,_,_,_,_,hc⟩ := rows_ok hr
        simp only [valid,Bool.and_eq_true,beq_iff_eq] at hv
        refine ⟨v,c,d,h,hv.1.1.1,hv.1.1.2,hv.1.2,?_,mem,same,hr,hc⟩
        intro a ha
        obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
        exact Array.all_eq_true.mp hv.2 i hi
    · simp [OProg.runLog] at g

def missing (tag : Digest) (L : Log) : Option ByteArray := do
  let q ← Recover9.locate tag L
  return q.extract 1056 1200

theorem missing_eq {d st : Digest} {high : ByteArray} {L : Log}
    (mem : (digestBytes st ++ high,d) ∈ L) (size : high.size = 1616)
    (unique : ∀ a, (a,d) ∈ L → a = digestBytes st ++ high) :
    missing d L = some ((digestBytes st ++ high).extract 1056 1200) := by
  have len : (digestBytes st ++ high).size = 32 + 101*16 := by
    rw [ByteArray.size_append,show (digestBytes st).size = 32 from st.size_toArray,size]
  simp [missing,Recover9.locate_eq mem len unique]

-- The extractor takes only the statement, wire and log. It has no access to
-- the capture, the verification key, or the elimination pivots of fill9.
def patch (data block : ByteArray) :=
  data.extract 0 Transport.tagAt ++ block ++ data.extract (Transport.tagAt+144) data.size

def recoverBody (stmt : Digest) (pi : Proof) (L : Log) :
    Option (PrefixData × Initial.Data × ByteArray) := do
  let (p,s) ← Initial.recover stmt pi L
  let o ← Transport.decode (pi.extract 0 (pi.size-59))
  if h : o.tag.data.size = 32 then
    let block ← missing ⟨o.tag.data,h⟩ L
    return (p,s,patch o.data block)
  else none

theorem recovered_or_collision {capture : Capture} {vk stmt : Digest} {pi : Proof} {L : Log}
    (ok : (terminal true (reader capture) vk stmt pi).runLog L = some true) :
    ∃ o p s, ∃ v : Pending, ∃ st d, Transport.decode (pi.extract 0 (pi.size-59)) = some o ∧
      Initial.recover stmt pi L = some (p,s) ∧ v.high.size = 1616 ∧
      v.samples.size = 9 ∧ (∀ a ∈ v.samples, terminalCheck a (tailPoly v.high) = true) ∧
      (digestBytes st ++ v.high,d) ∈ L ∧ digestBytes d = o.tag ∧
      (recoverBody stmt pi L = some (p,s,patch o.data (v.high.extract 1024 1168)) ∨
       ∃ q, (q,d) ∈ L ∧ q ≠ digestBytes st ++ v.high) := by
  obtain ⟨o,p,s,_,_,_,_,ho,hp,_,_,_,_,_,_,_,_,hr⟩ := accepted ok
  obtain ⟨v,c,d,_,hs,hn,_,tests,mem,same,_,_⟩ := committed hr
  refine ⟨o,p,s,v,c.st,d,ho,hp,hs,hn,tests,mem,same,?_⟩
  by_cases unique : ∀ q, (q,d) ∈ L → q = digestBytes c.st ++ v.high
  · left
    have hm := missing_eq mem hs unique
    have slice : (digestBytes c.st ++ v.high).extract 1056 1200 = v.high.extract 1024 1168 :=
      ByteArray.extract_append_size_add' (i := 1024) (j := 1168) (k := 32)
        (show 32 = (digestBytes c.st).size from c.st.size_toArray.symm)
    rw [slice] at hm
    have sz : o.tag.data.size = 32 := by rw [← same]; exact d.size_toArray
    have tag : (⟨o.tag.data,sz⟩ : Digest) = d := by
      have e := congrArg ByteArray.data same
      exact Vector.toArray_inj.mp e.symm
    simp [recoverBody,hp,ho,tag,hm]
    exact sz
  · right
    push Not at unique
    exact unique

end Trial.Entry.Opening

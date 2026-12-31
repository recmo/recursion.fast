import SwitchBatch76Rows
import SwitchBatch76Rounds

-- A posted switch records the exact query and the prior log. These
-- observations also reconstruct the next seed and all switch samples.
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule

variable {L t u : Log} {c w a : Cursor} {l : Layer} {cs : Pairs} {s z : PartialOpening}
    {X : Coordinates} {d : Handoff} {n i price : Nat} {r : FE2}

theorem drop_eq (g : Adds t u n) : u.drop n = t := by
  obtain ⟨len,b,eq⟩ := g
  have e : u = b.reverse ++ t := by
    simpa only [List.reverse_append,List.reverse_reverse] using (congrArg List.reverse eq).symm
  rw [e,List.length_append] at len
  rw [e,show n = b.reverse.length by omega,List.drop_left]

theorem cut_eq (g : Adds t u n) (len : t.length = i) : cut u i = t := by
  rw [cut,g.len,← len,Nat.add_sub_cancel_left,drop_eq g]

def post (t : Log) (a w : Cursor) := ((groupSeg a w).query,w.st)::t

theorem post_add (t : Log) (a w : Cursor) : Adds t (post t a w) 1 :=
  Adds.step _ _

theorem post_read (run : Success L (group price) a r w) (g : Adds (post t a w) u n)
    (len : t.length = i) :
    queryAt u i = (groupSeg a w).query ∧ BEEP.val (digestAt u i) = r := by
  have sl := (Slot.head (groupSeg a w).query w.st t).next g
  rw [len] at sl
  rw [sl.query,sl.digest]
  exact ⟨rfl,FE2.toE2_injective (group_ok run).2.2.2.1⟩

def exactInput (P : PolyWeight) (a : Handoff) : Input :=
  ⟨P,a.claim.toE2,a.all⟩

structure Posted (L t : Log) (l : Layer) (X : Coordinates) (s z : PartialOpening) (cs : Pairs)
    (d : Handoff) (a w : Cursor) : Prop where
  len : t.length = drawIndex l+3
  size : (groupSeg a w).query.size = 40 + queries l * 256
  hist : History L (groupSeg a w).query t
  run : Success L (group (9+queries l)) a d.scalar w
  seed : SeedView (nextLayer l) (t.drop 3) d.high z.next
  count : d.all.length ≤ 9+queries l
  exact : ∀ W, input l X ⟨W,s.target,s.next.2⟩ (groupSeg a w).query t =
    exactInput (project W cs) d

theorem Posted.next (e : Posted L t l X s z cs d a w) (ne : l ≠ .last) :
    Track L (post t a w) w.st ∧ (post t a w).length = blockIndex (nextLayer l) ∧
    w.pending = .empty := by
  obtain ⟨_,mem,_,_,_,_,empty⟩ := group_ok e.run
  refine ⟨e.hist.step mem,?_,empty⟩
  rw [(post_add _ _ _).len,e.len]
  cases l <;> first | contradiction | rfl

theorem played (ne : l ≠ .last) (log : Matching X L l)
    (run : d.Played L l s z cs c w) (start : Track L t c.st)
    (len : t.length = blockIndex l) (empty : c.pending = .empty) :
    ∃ a k n, Adds t k n ∧ Posted L k l X s z cs d a w := by
  obtain ⟨b,v,f,y,e,size,a,fold,read,seed,adv,rows,grouped⟩ := run
  obtain ⟨u,g,endFold,emp,pairs,rep,count⟩ := replay_block fold start len empty
  have index : u.length = seedIndex (nextLayer l) := by
    rw [g.len,len]
    cases l <;> first | contradiction | rfl
  obtain ⟨_,_,sz,rfl⟩ := take_ok read
  obtain ⟨j,h,draw,zero,view⟩ := seed_view seed adv endFold index (by
    simp only [emp,ByteArray.empty_append,sz])
  have pen : b.pending ++ d.high = d.high := by rw [emp,ByteArray.empty_append]
  rw [show ({b with k := b.k+64,pending := b.pending ++ d.high} : Cursor).pending = d.high from pen] at view
  have length : j.length = drawIndex l := by
    rw [h.len,index]
    cases l <;> first | contradiction | rfl
  obtain ⟨k,x,afterDraw,recRows,bound,bytes⟩ := rows_replay ne log rows grouped zero draw length
  refine ⟨a,k,_,g.trans (h.trans x),by rw [x.len,length],bytes,?_,grouped,?_,?_,?_⟩
  · apply afterDraw.atQuery
    change (groupSeg a w).query.size ≤ queryCap
    rw [bytes]
    cases l <;> decide
  · rw [drop_eq x]
    exact view
  · rw [Handoff.all,Array.length_toList,Array.size_append,count]
    omega
  · intro W
    rw [input,drop_eq x,show k.drop 34 = u from drop_eq (h.trans x),pairs h]
    dsimp only
    rw [recRows,rep,exactInput,Handoff.all,Array.toList_append]

end
end Trial.Entry.Opening.Trace.Route.SwitchBatch

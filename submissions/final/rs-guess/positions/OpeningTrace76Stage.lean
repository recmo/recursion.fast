import OpeningTrace76SeedView

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP
open _root_.Trial.Entry.Opening.Trace.Auth
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

def nextLayer (l : Layer) := if l == .first then Layer.middle else .last

structure Ready (L : Log) (l : Layer) (s : PartialOpening) (c : Cursor) : Prop where
  tracked : ∃ t, t.length = blockIndex l ∧ Track L t c.st ∧ c.pending = .empty ∧ SeedSlot l t s.next.1

structure DrawAt (L : Log) (l : Layer) (root : Digest) (cs : Pairs) (c : Cursor) (t : Log) : Prop where
  len : t.length = drawIndex l
  hist : History L (request c) t
  slot : SeedSlot l t root
  pairs : challenges l t = cs

def Switch (L : Log) (l : Layer) (s z : PartialOpening) (cs : Pairs) :=
  ∃ ss y high out size e a r t, z = advanceClaim l s cs ss y high z.next out r ∧
    Openings L l s.next.1 cs #[] e (size,out) a ∧ DrawAt L l s.next.1 cs e t ∧
    SeedView (nextLayer l) t high z.next

variable {L : Log} {l : Layer} {cs : Pairs} {s z : PartialOpening} {c w : Cursor}

theorem early_stage (ne : l ≠ .last) (early : Early L l s c z w cs)
    (ready : Ready L l s c) : Switch L l s z cs ∧ Ready L (nextLayer l) z w := by
  obtain ⟨ss,y,b,high,v,initial,f,d,e,size,out,a,r,fold,read,_,seed,adv,rows,grouped,eq⟩ := early
  obtain ⟨t,len,start,empty,slot⟩ := ready.tracked
  obtain ⟨u,g,endFold,emp,pairs⟩ := block_track fold start len empty
  have index : u.length = seedIndex (nextLayer l) := by
    rw [g.len,len]
    cases l <;> first | contradiction | rfl
  obtain ⟨_,_,sz,rfl⟩ := take_ok read
  obtain ⟨j,h,draw,zero,view⟩ := seed_view seed adv endFold index (by
    simp only [emp,ByteArray.empty_append,sz])
  have pen : b.pending ++ high = high := by rw [emp,ByteArray.empty_append]
  rw [show ({b with k := b.k+64,pending := b.pending ++ high} : Cursor).pending = high from pen] at view
  obtain ⟨k,x,afterDraw⟩ := draw_track ne (openings rows) draw
  obtain ⟨m,z1,afterGroup,em⟩ := group_track grouped afterDraw (rows_bound rows zero)
  have length : j.length = drawIndex l := by
    rw [h.len,index]
    cases l <;> first | contradiction | rfl
  have length' : m.length = blockIndex (nextLayer l) := by
    rw [z1.len,x.len,length]
    cases l <;> first | contradiction | rfl
  rw [eq]
  exact ⟨⟨ss,y,high,out,size,e,a,r,j,rfl,openings rows,
    ⟨length,draw_hist draw,slot.next (g.trans h),pairs h⟩,view⟩,
    ⟨m,length',afterGroup,em,view.slot.next (x.trans z1)⟩⟩

def terminalAt (t : Log) : Array FE2 :=
  tailPoly ((t.head?.getD default).1.extract 32 (32+1616))

theorem final_stage {v : Pending} {lambda : FE2} {tag : Digest}
    (last : Last L lambda s c v w) (ready : Ready L .last s c)
    (lenHigh : v.high.size = 1616) (logged : (digestBytes w.st ++ v.high,tag) ∈ L) :
    ∃ t, DrawAt L .last s.next.1 v.cs {w with st := tag,pending := .empty} t ∧
      terminalAt t = tailPoly v.high := by
  obtain ⟨t,len,start,empty,slot⟩ := ready.tracked
  obtain ⟨_,_,_,_,fold,_,read,_⟩ := last
  obtain ⟨u,g,endFold,_,pairs⟩ := block_track fold start len empty
  have same : w.st = _ := congrArg Cursor.st (take_raw read).2.2.2
  rw [← same] at endFold
  let pair := (digestBytes w.st ++ v.high,tag)
  have cap : (digestBytes w.st ++ v.high).size ≤ queryCap := by
    rw [ByteArray.size_append,show (digestBytes w.st).size = 32 from w.st.size_toArray,lenHigh]
    decide
  have tr := endFold.step cap logged
  have h := Adds.step u pair
  refine ⟨pair::u,⟨?_,draw_hist tr,slot.next (g.trans h),pairs h⟩,?_⟩
  · rw [List.length_cons,g.len,len]
    rfl
  · have size : (digestBytes w.st).size = 32 := w.st.size_toArray
    simp only [terminalAt,pair,List.head?_cons,Option.getD_some,
      Lvm6.CompactB.ByteArray.extract_append_right_exact _ _ _ _ size.le,size]
    change tailPoly (v.high.extract 0 1616) = _
    rw [← lenHigh,ByteArray.extract_zero_size]

end
end Trial.Entry.Opening.Trace.Route

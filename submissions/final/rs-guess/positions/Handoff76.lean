import Endpoint76

namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP Route
open _root_.Trial.Entry.Opening.Trace.Auth
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

def Handoff.Seen (h : Handoff) (L : Log) (l : Layer) (s z : PartialOpening) (cs : Pairs) :=
  h.step l s cs z ∧ ∃ size e a t w,
    Openings L l s.next.1 cs #[] e (size,h.rows) a ∧ DrawAt L l s.next.1 cs e t ∧
    SeedView (nextLayer l) t h.high z.next ∧ Success L (group (9+queries l)) a h.scalar w

def Handoff.Played (h : Handoff) (L : Log) (l : Layer) (s z : PartialOpening)
    (cs : Pairs) (c w : Cursor) : Prop :=
  ∃ b v f d e size a,
    Four L l c b s.next.2 s.target cs h.samples h.claim ∧
    Success L (takeBytes 64) b h.high v ∧
    Success L (trialSeed (nextLayer l)) v z.next f ∧
    Success L advance f d e ∧
    Success L (trialRows l s.next.1 cs #[]) e (size,h.rows) a ∧
    Success L (group (9+queries l)) a h.scalar w

variable {L : Log} {l : Layer} {cs : Pairs} {s z : PartialOpening} {c w : Cursor}

theorem Early.observe (ne : l ≠ .last) (early : Early L l s c z w cs)
    (ready : Ready L l s c) : (∃ h : Handoff, h.Seen L l s z cs ∧ highBlock h.high 0 = true ∧ h.Played L l s z cs c w ∧
      ∃ b, Four L l c b s.next.2 s.target cs h.samples h.claim) ∧ Ready L (nextLayer l) z w := by
  obtain ⟨ss,y,b,high,v,initial,f,d,e,size,out,a,r,fold,read,guarded,seed,adv,rows,grouped,eq⟩ := early
  obtain ⟨t,len,start,empty,slot⟩ := ready.tracked
  obtain ⟨u,g,endFold,emp,pairs⟩ := block_track fold start len empty
  have index : u.length = seedIndex (nextLayer l) := by
    rw [g.len,len]
    cases l <;> first | contradiction | rfl
  have taken := read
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
  exact ⟨⟨⟨ss,y,high,out,r⟩,⟨rfl,size,e,a,j,w,openings rows,
    ⟨length,draw_hist draw,slot.next (g.trans h),pairs h⟩,view,grouped⟩,guarded,⟨b,_,f,d,e,size,a,fold,taken,seed,adv,rows,grouped⟩,b,fold⟩,
    ⟨m,length',afterGroup,em,view.slot.next (x.trans z1)⟩⟩

end
end Trial.Entry.Opening.Trace

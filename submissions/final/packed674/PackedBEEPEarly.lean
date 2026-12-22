import PackedBEEPStage

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Adaptive
open Machine Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

structure Early where
  block : Block
  ss : Array Packed674.Sample
  y : FE2
  high : ByteArray
  rows : Array Packed674.Sample
  r : FE2
  groupStart : Cursor
  request : Request

def Early.samples (e : Early) := (e.ss ++ e.rows).toList
def Early.tail (e : Early) := highFour e.high
def Early.mixed (e : Early) (k : Fin 3) (ts : Array Term) :=
  mix (Basis.bits k) e.r e.tail e.y ts e.samples

structure EarlyRun (L : Log) (k : Fin 3) (s z : Wire.State) (c t : Cursor) (e : Early) : Prop where
  fold : ∃ u v, Folded L k s c u e.block e.ss e.y ∧ Success L (takeBytes 64) u e.high v
  seedLink : ∃ u v, Folded L k s c u e.block e.ss e.y ∧ Success L (takeBytes 64) u e.high v ∧
    Success L (Wire.seed (if tree k == .first then .middle else .last)) v z.1 e.request.cursor
  auth : Auth L k s.1.1 e.block s.2.2.2.2.2 e.rows e.request
  group : Success L (Wire.group (9+(tree k).draws)) e.groupStart e.r t
  start : Anchored L e.groupStart.st
  target : z.2.1 = (e.mixed k s.2.2.2.2.1).1
  terms : z.2.2.2.2.1 = (e.mixed k s.2.2.2.2.1).2.1
  alphas : z.2.2.2.1.toList = s.2.2.2.1.toList ++ e.block.alphas
  authLink : ∃ n, Success L (authenticate (tree k) s.1.1 e.block.challenges s.2.2.2.2.2)
    e.request.cursor (n,e.rows) e.groupStart

variable {L : Log} {k l : Fin 3} {s z : Wire.State} {c t : Cursor}

def Early.Seeds (e : Early) (L : Log) (k l : Fin 3) (s z : Wire.State) (c : Cursor) (q : ByteArray) :=
  ∃ u v, Folded L k s c u e.block e.ss e.y ∧ Success L (takeBytes 64) u e.high v ∧
    Seeded L l z.1 v e.request.cursor ∧ q = Wire.seedQuery v

theorem early_run {i j : Cursor} (hk : k ≠ 2) (nextLayer : (if tree k == .first then Layer.middle else .last) = tree l)
    (seed : Seeded L k s.1 i j) (anchor : Anchored L c.st)
    (h : Success L (stage (tree k) s) c (.yield z) t) :
    ∃ e, EarlyRun L k s z c t e ∧ e.block.seed.query = Wire.seedQuery i ∧
      s.1.2 = seedSamples e.block.seed.draw j.pending ∧
      ∃ u v, Folded L k s c u e.block e.ss e.y ∧ Success L (takeBytes 64) u e.high v ∧
        Seeded L l z.1 v e.request.cursor ∧ Anchored L t.st := by
  have ne : tree k ≠ .last := by fin_cases k <;> first | decide | contradiction
  obtain ⟨cs,ss,y,u,high,v,w,bytes,rows,p,r,b,acc,fold,read,seeded,auth,g,loop,eq⟩ :=
    transition ne h
  obtain ⟨block,cap,ch,pin,vals⟩ := folded_run seed anchor fold
  subst cs
  obtain ⟨au,_⟩ := folds_run fold anchor
  have av : Anchored L v.st := by rw [(take_ok read).2.2.2]; exact au
  have seedLink := seeded
  rw [nextLayer] at seeded
  have aw := (seed_run seeded av).1
  obtain ⟨ap,req,hreq,checked⟩ := auth_of_run auth aw
  rw [← hreq] at seedLink
  have mem := (group_ok g).2.1
  have et := combine_state loop
  have ea := combine_eq hk loop
  subst t acc
  refine ⟨⟨block,ss,y,high,rows,r,p,req⟩,⟨⟨u,v,cap,read⟩,⟨u,v,cap,read,seedLink⟩,checked,g,ap,?_,?_,?_,⟨bytes,by rw [hreq]; exact auth⟩⟩,
    pin,vals,u,v,cap,read,⟨by rw [hreq]; exact ⟨seeded,av⟩⟩,⟨_,ap.extend _,mem⟩⟩
  · rw [eq]; rfl
  · rw [eq]; rfl
  · rw [eq]
    simp only [Array.toList_append,Array.toList_map]
    rfl

end
end Packed674.BEEP

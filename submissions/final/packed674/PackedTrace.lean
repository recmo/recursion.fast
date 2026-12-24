import PackedAuthRun

namespace Packed674.Wire
open RecursionFast Lvm Lvm.FS Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 440000
variable {L : Log} {c t : Cursor} {l : Layer} {s z : State}

theorem combine_state {xs : Array Sample} {high : ByteArray} {r : FE2} {init out}
    (h : Success L (forIn xs init (combine l high r)) c out t) : t = c := by
  rw [← Array.forIn_toList] at h
  generalize xs.toList = ys at h
  induction ys generalizing c init with
  | nil => rw [List.forIn_nil] at h; exact (pure_ok h).2
  | cons a ys ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step,u,hu,h⟩ := success_bind h
    unfold combine at hu
    obtain ⟨rfl,rfl⟩ := pure_ok hu
    exact ih h

structure Checked (L : Log) (l : Layer) (root : Digest) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : Prop where
  four : cs.size = 4
  prices : ∀ j : Fin 4, LoggedPair L (priceAt l j.val) cs[j.val]!
  samples : ∃ d nonce ps last u rows, Anchored L d ∧
    (l.draw d nonce).runLog L = some (some (ps,last)) ∧ ps.length = l.draws ∧
    Evidence l root L cs poly ps u #[] rows

theorem transition_run (ne : l ≠ .last) (h : Success L (stage l s) c (.yield z) t)
    (a : Anchored L c.st) (hb : ¬ FullBad L) :
    Anchored L t.st ∧ t.pi = c.pi ∧ z.2.2.2.2.2 = s.2.2.2.2.2 ∧
    (∃ i, FrozenRoot (if l == .first then .middle else .last) L z.1.1 i) ∧
    ∃ cs : Array (FE2 × FE2), z.2.2.2.1 = s.2.2.2.1 ++ cs.map Prod.fst ∧ Checked L l s.1.1 cs s.2.2.2.2.2 := by
  obtain ⟨cs,ss,y,u,high,v,w,bytes,rows,p,r,b,acc,fold,read,seeded,auth,g,loop,eq⟩ :=
    transition ne h
  obtain ⟨au,pu,_,eu,four,pairs⟩ := folds_run fold a
  obtain ⟨_,_,sz,rfl⟩ := take_ok read
  obtain ⟨i,frozen⟩ := frozen_seed seeded au hb (by rw [ByteArray.size_append,eu,sz]; decide)
  obtain ⟨aw,pw,_⟩ := seed_run seeded au
  obtain ⟨ap,pp,_,d,ps,f,mem,draw,hl,ev⟩ := auth_run auth aw
  obtain ⟨_,hm,_,_,pb,_⟩ := group_ok g
  rw [combine_state loop]
  refine ⟨⟨_,ap.extend _,hm⟩,pb.trans (pp.trans (pw.trans pu)),?_,⟨i,frozen⟩,cs,?_,four,pairs,
    d,_,ps,_,f,rows,⟨_,aw.extend _,mem⟩,draw,hl,ev⟩ <;> rw [eq]

theorem terminal_run (h : Success L (stage .last s) c (.yield z) t) (a : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ z.2.2.2.2.2.size = 132 ∧
    ∃ cs : Array (FE2 × FE2), z.2.2.2.1 = s.2.2.2.1 ++ cs.map Prod.fst ∧ Checked L .last s.1.1 cs z.2.2.2.2.2 := by
  obtain ⟨cs,ss,y,u,high,v,bytes,rows,fold,read,poly,_,auth,eq⟩ := terminal h
  obtain ⟨au,pu,_,_,four,pairs⟩ := folds_run fold a
  obtain ⟨_,_,_,rfl⟩ := take_ok read
  obtain ⟨at',pt,_,d,ps,f,mem,draw,hl,ev⟩ := auth_run auth au
  refine ⟨at',pt.trans pu,by rw [poly,Array.size_ofFn],cs,?_,four,pairs,
    d,_,ps,_,f,rows,⟨_,au.extend _,mem⟩,draw,hl,ev⟩
  exact congrArg (fun x : State => x.2.2.2.1) eq

end Packed674.Wire

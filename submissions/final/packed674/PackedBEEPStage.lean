import PackedBEEPRequired
import PackedBEEPIgnore
import PackedTrace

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

structure Seeded (L : Log) (k : Fin 3) (init : Digest × Array Packed674.Sample) (c t : Cursor) : Prop where
  source : Success L (Wire.seed (tree k)) c init t ∧ Anchored L c.st

structure Folded (L : Log) (k : Fin 3) (s : Wire.State) (c u : Cursor)
    (b : Block) (ss : Array Packed674.Sample) (y : FE2) : Prop where
  run : Success L (folds (tree k) s.1.2 s.2.1) c (b.challenges,ss,y) u
  seen : b.Observed L k
  layout : b.Layout L c u s.1.2
  seed : ∃ i j, Success L (Wire.seed (tree k)) i s.1 j ∧ Anchored L i.st ∧
    b.seed.query = Wire.seedQuery i ∧ Chain L b.seed.query ∧ Finish L b.seed.query j.st b.seed.draw
  probes : ∀ i, fullRead b.first.data.cs (fullProbes b.seed.fields i)
  input : b.first.data.cs = s.1.2.toList
  output : b.last.out = ss.toList
  claim : b.claim s.2.1.toE2 = y.toE2
  size : ss.size = 9

structure Request where
  cursor : Cursor
  state : Digest

def Request.nonce (r : Request) := r.cursor.pi.extract r.cursor.k (r.cursor.k+8)
def Request.query (r : Request) := digestBytes r.state ++ r.nonce

structure Auth (L : Log) (k : Fin 3) (root : Digest) (b : Block)
    (poly : Array FE2) (rows : Array Packed674.Sample) (r : Request) : Prop where
  anchor : Anchored L r.cursor.st
  mem : (digestBytes r.cursor.st ++ r.cursor.pending,r.state) ∈ L
  draw : ∃ ps last u, Anchored L r.state ∧
    ((tree k).draw r.state r.nonce).runLog L = some (some (ps,last)) ∧ ps.length = (tree k).draws ∧
    Evidence (tree k) root L b.challenges poly ps u #[] rows

variable {L : Log} {k : Fin 3} {s z : Wire.State} {c t u : Cursor}
    {cs : Array (FE2 × FE2)} {ss : Array Packed674.Sample} {y : FE2}

theorem folded_run {i j : Cursor} (seed : Seeded L k s.1 i j) (anchor : Anchored L c.st)
    (h : Success L (folds (tree k) s.1.2 s.2.1) c (cs,ss,y) u) :
    ∃ b, Folded L k s c u b ss y ∧ b.challenges = cs ∧ b.seed.query = Wire.seedQuery i ∧
      s.1.2 = seedSamples b.seed.draw j.pending := by
  obtain ⟨hi,ai⟩ := seed.source
  obtain ⟨seg,seen,query,chain,finish,exactTargets,read⟩ := seed_capture hi ai
  obtain ⟨b,observed,layout,es,input,ch,out,claim⟩ := capture h anchor seg seen (fun i => full_to_read (read i))
  subst seg cs
  exact ⟨b,⟨h,observed,layout,⟨i,j,hi,ai,query,chain,finish⟩,by rw [input]; exact read,input,out,claim,
    by rw [folds_count h,seed_size hi]⟩,rfl,query,exactTargets⟩

theorem auth_of_run {b : Block} {root : Digest} {poly : Array FE2} {bytes : Nat}
    (h : Success L (authenticate (tree k) root b.challenges poly) c (bytes,ss) t)
    (anchor : Anchored L c.st) : Anchored L t.st ∧ ∃ r : Request, r.cursor = c ∧ Auth L k root b poly ss r := by
  obtain ⟨a,_,_,d,ps,f,mem,draw,hl,ev⟩ := auth_run h anchor
  exact ⟨a,⟨c,d⟩,rfl,anchor,mem,⟨ps,_,f,⟨_,anchor.extend _,mem⟩,draw,hl,ev⟩⟩

end
end Packed674.BEEP

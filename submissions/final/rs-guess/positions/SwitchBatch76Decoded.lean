import SwitchBatch76Source

-- Recover the weights entering all three four-round blocks. Later
-- extensions of the same block history decode to the same prior.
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

open Public
attribute [local irreducible] message BEEP.projected First.projected Machine.frozenPrefix
  Public.allTerms FirstBatch.Fits input earlyPoly project Columns14.mix Capture.target
  Capture.shared DynamicMatrix.evaluate

variable {L t h : Log} {a w : Cursor} {X : Coordinates} {vk stmt : Digest} {pi : Proof}
    {template : Checked} {base : Dispatch} {d : Record76 L} {n : Nat}

def transferLate (m : Input) (high : ByteArray) (r : FE2) (samples : Array Sample) : Prior :=
  let W := transfer (lowRecode 4 (Basis.bits 2) (97*2^4)) m.proj r.toE2 m.samples
  ⟨W,(Columns14.mix 4 r (highFour high) (pack m.y) #[] m.samples).1,samples⟩

def latePrior (X : Coordinates) (cl : FirstBatch.Claim) (t : Log) : Prior :=
  let i := drawIndex .middle+3
  let h := cut t i
  transferLate (input .middle X (prior .middle X cl t) (queryAt t i) h)
    (highAt .last (h.drop 3)) (BEEP.val (digestAt t i)) (samplesAt (h.drop 3) (seedIndex .last))

def decoded (l : Layer) (X : Coordinates) (cl : FirstBatch.Claim) (h : Log) :=
  if l == .last then latePrior X cl h else prior l X cl h

def last (d : Record76 L) : Prior :=
  ⟨lastWeight d.weight d.u.first d.u.mid d.u.d d.u.e,d.u.k.target,d.u.k.next.2⟩

def expected (stmt : Digest) (d : Record76 L) : Layer → Prior
  | .first => initial stmt d
  | .middle => middle d
  | .last => last d

structure Decoded (vk stmt : Digest) (template : Checked) (d : Record76 L) (X : Coordinates)
    (l : Layer) (t : Log) (st : Digest) : Prop where
  fits : ∀ {q : ByteArray} {h : Log} {n : Nat} {pre tail : Log} {y : Digest},
    Adds t h n → History L q h → L = (pre ++ [(q,y)]) ++ tail →
      FirstBatch.Fits vk template.val pre (cut h (37+gridSpan)) (clOf stmt d)
  prior : ∀ {h : Log} {n : Nat}, Adds t h n → decoded l X (clOf stmt d) h = expected stmt d l
  len : t.length = blockIndex l
  track : Track L t st

theorem ignoreTerms (r y : FE2) (high : Array FE2) (ss : List Sample)
    (terms : Array Term) :
    (Columns14.mix 4 r high y #[] ss).1 = (Columns14.mix 4 r high y terms ss).1 := by
  apply FE2.toE2_injective
  unfold Columns14.mix
  exact (Columns14.mix_read 4 r high ss (y,#[],r) (fun _ _ => 0)).1.trans
    (Columns14.mix_read 4 r high ss (y,terms,r) (fun _ _ => 0)).1.symm

theorem transferLate_eq (ok : d.Valid template vk stmt pi) :
    transferLate (exactInput (BEEP.projected d.u.mid (midWeight d.weight d.u.first d.u.d)) d.u.e)
      d.u.e.high d.u.e.scalar d.u.k.next.2 = last d := by
  have eq := congrArg PartialOpening.target ok.blocks.seen₁.1
  have y : pack d.u.e.claim.toE2 = d.u.e.claim :=
    Function.leftInverse_invFun FE2.toE2_injective _
  simp only [transferLate,exactInput,y,last,eq]
  rw [ignoreTerms _ _ _ _ d.u.j.terms]
  rfl

theorem latePrior_eq (ok : d.Valid template vk stmt pi)
    (e : Posted L t .middle X d.u.j d.u.k d.b d.u.e a w)
    (mid : prior .middle X (clOf stmt d) h = middle d) (g : Adds (post t a w) h n) :
    latePrior X (clOf stmt d) h = last d := by
  obtain ⟨key,value⟩ := post_read e.run g e.len
  have cut := cut_eq ((post_add _ _ _).trans g) e.len
  have act : input .middle X (middle d) (groupSeg a w).query t =
      exactInput (BEEP.projected d.u.mid (midWeight d.weight d.u.first d.u.d)) d.u.e := by
    rw [middle,e.exact,← ok.blocks.mid.2.2.1,mid_project]
  have high : highAt .last (t.drop 3) = d.u.e.high := e.seed.highEq
  have samples : samplesAt (t.drop 3) (seedIndex .last) = d.u.k.next.2 := e.seed.samples
  simp only [latePrior,mid,cut,key,value,act,high,samples,transferLate_eq ok]

theorem decode_chain {x y : Cursor} (ok : d.Valid template vk stmt pi)
    (safe : Safe X (polynomials X) base L)
    (read : Success L (takeBytes 48) (initialCursor d.o d.z.st) d.u.answers a)
    (run : Success L (group 4) a d.v.eq.lambda w)
    (p₀ : d.u.d.Played L .first (init stmt d) d.u.j d.a w x)
    (p₁ : d.u.e.Played L .middle d.u.j d.u.k d.b x y) :
    (∃ h, Decoded vk stmt template d X .first h w.st) ∧
    (∃ h, Decoded vk stmt template d X .middle h x.st) ∧
    (∃ h, Decoded vk stmt template d X .last h y.st) := by
  obtain ⟨u,root,start,len,empty⟩ := source ok safe.clean read run
  obtain ⟨a,t,n,fromStart,e⟩ := played (by decide) (safe.consistent .first) p₀ start len empty
  obtain ⟨next,nlen,nempty⟩ := e.next (by decide)
  obtain ⟨b,h,m,fromMiddle,f⟩ := played (by decide) (safe.consistent .middle) p₁ next nlen nempty
  obtain ⟨finish,flen,_⟩ := f.next (by decide)
  have g := fromStart.trans (post_add t a x)
  have z := fromMiddle.trans (post_add h b y)
  refine ⟨⟨u,root.fits,?_,len,start⟩,⟨post t a x,?_,?_,nlen,next⟩,⟨post h b y,?_,?_,flen,finish⟩⟩
  · intro j k add
    simp only [decoded,expected,prior,beq_self_eq_true,ite_true,ite_eq_right (by decide : ¬ (Layer.first == Layer.last) = true),root.first add]
  · intro q j k pre tail d add
    exact root.fits (g.trans add)
  · intro j k add
    rw [decoded,expected,ite_eq_right (by decide : ¬ (Layer.middle == Layer.last) = true)]
    exact middle_eq ok e (root.first (g.trans add)) add
  · intro q j k pre tail d add
    exact root.fits (g.trans (z.trans add))
  · intro j k add
    rw [decoded,expected,beq_self_eq_true,ite_eq_left rfl]
    exact latePrior_eq ok f (middle_eq ok e (root.first (g.trans (z.trans add))) (z.trans add)) add

end
end Trial.Entry.Opening.Trace.Route.SwitchBatch

import Record76
import FrontBatch76Clear

-- The switch test reads its entire input from the earlier log and the
-- current query. In particular it never reads the digest being charged.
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

def cut (t : Log) (n : Nat) := t.drop (t.length - n)

def pack : E2 → FE2 := Function.invFun FE2.toE2

def advanceRound {n : Nat} (e : Round n) (target : E2) :=
  e.data.next target (e.a.toE2,e.b.toE2)

def nextSamples (l : Layer) (u : Round (third l)) (q : ByteArray) : List Sample :=
  if h : l = .first then u.out
  else
    let v : Round (0+2) := (show third l = 0+2 by simp [third,h]) ▸ u
    u.out ++ [v.fresh q]

def replay (l : Layer) (t : Log) (ss : Array Sample) (target : FE2) : List Sample × E2 :=
  let d := behind 2 t
  let c := behind (third l+2) d.2
  let b := behind 5 c.2
  let a := behind 6 b.2
  let r := BEEP.restore (count l 0 - 6) ss.toList a.1
  let s := BEEP.restore (count l 1 - 6)
    (r.out ++ [r.fresh (BEEP.pending (count l 1 - 6) b.1.query)]) b.1
  let u := BEEP.restore (count l 2 - 6)
    (s.out ++ [s.fresh (BEEP.pending (count l 2 - 6) c.1.query)]) c.1
  let xs := nextSamples l u (BEEP.pending (count l 3 - 6) d.1.query)
  let v := BEEP.restore (count l 3 - 6) xs d.1
  (v.out,advanceRound v (advanceRound u (advanceRound s (advanceRound r target.toE2))))

def drawPos (l : Layer) (t : Log) : List Nat :=
  let i := drawIndex l
  let a := digestBytes (digestAt t i)
  (positions l (a.extract 0 16 ++ a.extract 24 32) 4 ++
    positions l (digestBytes (digestAt t (i+1))) 6 ++
    positions l (digestBytes (digestAt t (i+2))) 6).take (queries l)

def rowInputs (l : Layer) (x : Coordinates) (cs : Pairs) :
    List Nat → ByteArray → Array Sample → Array Sample
  | [],_,rs => rs
  | p::rest,v,rs =>
      let point := if hp : p < sites l then (x l ⟨p,hp⟩).toNat else 0
      rowInputs l x cs rest (v.extract 256 (256+rest.length*256))
        (collect l cs point (v.extract 0 256) rs)

def project (W : Weight) (a : Pairs) : PolyWeight :=
  (foldFn (foldFn (foldFn (foldFn W a[0]!.1.toE2) a[1]!.1.toE2) a[2]!.1.toE2)
    a[3]!.1.toE2).comp constantTuple

structure Prior where
  W : Weight
  target : FE2
  samples : Array Sample

structure Input where
  proj : PolyWeight
  y : E2
  samples : List Sample

def input (l : Layer) (X : Coordinates) (p : Prior) (q : ByteArray) (t : Log) : Input :=
  let a := challenges l (t.drop 3)
  let r := replay l (t.drop 34) p.samples p.target
  let rows := rowInputs l X a (drawPos l t) (absorbed q) #[]
  ⟨project p.W a,r.2,r.1 ++ rows.toList⟩

def firstPrior (cl : FirstBatch.Claim) (t : Log) : Prior :=
  let i := 37+gridSpan
  let lambda := BEEP.val (digestAt t i)
  let answers := (queryAt t i).extract 32 80
  let state := Columns14.Reader.start (cl.root,cl.samples) cl.target answers lambda
  ⟨frontWeight (Bridge.placed (Public.allTerms cl.result)) lambda.toE2,state.target,cl.samples⟩

def nextPrior (m : Input) (high : ByteArray) (r : FE2) (samples : Array Sample) : Prior :=
  let W := transfer (lowRecode 4 (Basis.bits 1) (97*2^8)) m.proj r.toE2 m.samples
  ⟨W,(Columns14.mix 8 r (highFour high) (pack m.y) #[] m.samples).1,samples⟩

def prior (l : Layer) (X : Coordinates) (cl : FirstBatch.Claim) (t : Log) : Prior :=
  let p := firstPrior cl t
  if l == .first then p else
    let i := drawIndex .first+3
    let h := cut t i
    nextPrior (input .first X p (queryAt t i) h) (highAt .middle (h.drop 3))
      (BEEP.val (digestAt t i)) (samplesAt (h.drop 3) (seedIndex .middle))

def loss (m : Input) (P : E2[X]) :=
  switchEvent (m.proj P - m.y) P m.samples

def priced (l : Layer) (m : Input) (P : E2[X]) : Opening76Domain.Ordinary :=
  if h : (loss m P).card * 2^128 ≤ (9+queries l) * (2^128)^1 then
    Opening76Domain.fields (n := 0) (9+queries l) _ h
  else Opening76Domain.skip

def test (vk : Digest) (template : DynamicMatrix.Template) (X : Coordinates) (l : Layer)
    (pre : Log) (q : ByteArray) (hist : Log) : Opening76Domain.Ordinary :=
  if h : ∃ cl, FirstBatch.Fits vk template pre (cut hist (37+gridSpan)) cl then
    priced l (input l X (prior l X h.choose hist) q hist) (polynomials X l pre (hist.drop 3))
  else Opening76Domain.skip

def Fixed (vk : Digest) (t : DynamicMatrix.Template) (X : Coordinates) (base : Dispatch) : Prop :=
  ∀ (l : Layer) (pre : Log) (q : ByteArray) (hist : Log), l ≠ .last →
    hist.length = drawIndex l+3 → q.size = 40 + queries l * 256 →
    base pre q hist = (test vk t X l pre q hist).val

end
end Trial.Entry.Opening.Trace.Route.SwitchBatch

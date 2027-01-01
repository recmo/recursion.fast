import Plane76
import Sponge76
namespace Trial.Entry.Capture
open RecursionFast Lvm Packed674
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- The reference linear form also handles shapes outside the optimized layout.
def physicalTerms (r : Result) : List Bridge.Term :=
  typedTerms r.core.wire.ry ++ planeTerms r ++ (linkTerms r.link r.rho).toList

open LeanVM.Parameters Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Columns14.Internal Packed674.Unified.Terminal.Grid Tables

namespace Tile

structure Split where
  digit : Nat → FE2
  page : Nat → FE2

def splitPoint (bits : Nat) (x : List FE2) : Split :=
  ⟨(Bridge.lookup (x.take bits)).read, (Bridge.lookup (x.drop bits)).read⟩

-- A complete source page touches at most two destination pages.
-- Contract its two digit ranges once, independently of the page number.
def rect (u v : Split) (ug vg : Array GatherFactor) (w d pages : Nat) : FE2 :=
  let off := d%w
  let cut := w-off
  let a := dotGFArr ug vg 0 off cut
  let b := dotGFArr ug vg cut 0 off
  sumRangeFE2 pages fun i =>
    m2B (u.page i) (m2B a (v.page (d/w+i)) + m2B b (v.page (d/w+i+1)))

def atIndex (u : Split) (w i : Nat) := m2B (u.digit (i%w)) (u.page (i/w))

-- Only the digit gather and the page reader are used for scalar spans.
def scalarRow (u : Split) : Sponge.Row :=
  ⟨u.digit,u.page,prepareGather 256 u.digit,#[],default,⟨u.digit,u.page,#[],#[],u.digit,#[]⟩,[],0⟩

def segment (u : Sponge.Row) (v : Sponge.View) (s d n : Nat) : FE2 :=
  let lead := min n ((256-s%256)%256)
  let pages := (n-lead)/256
  let last := lead+pages*256
  Sponge.shifted v u s d lead +
    (if pages = 0 then 0 else
      rect ⟨u.digit,fun i => u.page ((s+lead)/256+i)⟩ ⟨v.low,v.high⟩
        u.digits v.mirror 256 (d+lead) pages) +
    Sponge.shifted v u (s+last) (d+last) (n-last)

def start (s : Span) := 2*((Bridge.rank (s.dst/2)).getD 0)+s.dst%2

def contiguous (s : Span) : Bool :=
  (List.range s.count).all fun j =>
    let n := start s+j
    let word := s.dst+j
    decide (n < 2*Bridge.live ∧ n%2 = word%2 ∧
      Bridge.route (word/2) = some (Bridge.slot (n/2)))

def regular := spans.all contiguous

-- The 449-word input spans start at word 60 of a source tile.
-- Rebase the 27 complete groups so the sponge's aligned sum applies.
def scalarGroups (x : List FE2) (u : Sponge.Row) :=
  Sponge.groups (x.take 8) u.page 0 0

def rebase (g : Sponge.Groups) (s : Nat) : Sponge.Groups :=
  let f := fun j => g.page ((s+4)/16+(j-128))
  {g with page := f, pages := prepareGather 27 (fun j => f (128+j))}

def shortSegment (u : Sponge.Row) (g : Sponge.Groups) (v : Sponge.View) (s d n : Nat) :=
  if n = 449 ∧ s%256 = 60 ∧ 573840 ≤ d+4 ∧ d+4 ≤ 581052 then
    Sponge.shifted v u s d 4 + Sponge.aligned (rebase g s) v.input (d+4) +
      Sponge.shifted v u (s+436) (d+436) 13
  else segment u v s d n

def scalars (u : Sponge.Row) (g : Sponge.Groups) (v : Sponge.View) : FE2 :=
  let c := m2B v.d0 invOnePlusGFE2 + m2B v.d1 (1+invOnePlusGFE2)
  m2B c (spans.map fun s => shortSegment u g v s.src (start s) s.count).sum

-- Each plane starts at a multiple of eight. Contract its first three bits once.
def rows (r : Result) : Array (FE2 × List FE2 × Split) :=
  let ry := r.core.wire.ry
  let points := powerRows (ry.take 14).toArray
  let hi := powerRows (Array.ofFn fun i : Fin 13 => eqAtFB (ry.drop 14) (32+i.val))
  let mu := r.core.μ
  Array.ofFn fun k : Fin 32 =>
    let scale := r.core.state.weights k * invFrobFE2 k.val (mu*mu)
    let x := (points.getD k.val #[]).toList
    (m2B scale (planeWeight (hi.getD k.val #[])),
     x,splitPoint 6 (x.drop 3))

-- All 32 planes use the same destination pages for a given twist.
def planeRect (ug vg up vp : Array GatherFactor) : FE2 :=
  let off := 145373%64
  let cut := 64-off
  m2B (dotGFArr ug vg 0 off cut) (dotGFArr up vp 0 0 32) +
  m2B (dotGFArr ug vg cut 0 off) (dotGFArr up vp 0 1 32)

abbrev PlaneGather := Array GatherFactor × Array GatherFactor

def planeDigits (r : Array (FE2 × List FE2 × Split)) : Built (Fin 32 → PlaneGather) :=
  let gs := Array.ofFn fun k : Fin 32 =>
    let src := (r.getD k.val (0,[],⟨fun _ => 0,fun _ => 0⟩)).2.2
    (prepareGather 64 src.digit,prepareGather 32 src.page)
  ⟨fun k => gs[k.val]'(by simp [gs])⟩

def bitPlanes (r : Array (FE2 × List FE2 × Split)) (digits : Fin 32 → PlaneGather) (v : Sponge.View) : FE2 :=
  let x := v.d1 :: v.stateLow
  let dst : Split := ⟨(Sponge.table (x.drop 3)).read,v.high⟩
  let vg := prepareGather 64 dst.digit
  let vp := prepareGather 33 fun i => dst.page (145373/64+i)
  ∑ k : Fin 32,
    let a := r.getD k.val (0,[],⟨fun _ => 0,fun _ => 0⟩)
    m2B (m2B a.1 (digitPair 3 a.2.1 x)) (planeRect (digits k).1 vg (digits k).2 vp)

-- Reuse the same destination weights as the sponge and the scalar projection.
def linkBank (v : Sponge.View) (n : Nat) : FE2 :=
  match Bridge.rank (n/4) with
  | none => 0
  | some i =>
    let j := 2*i+n/2%2
    m2B (if n%2 = 0 then v.d0 else v.d1) (m2B (v.low j) (v.high (j/256)))

-- Each packed pair represents the four terms emitted by emitPair. The
-- last four single words retain their original eight coefficients.
open Lvm6.Balanced
abbrev PairBatch := Array (Nat × FE2)
abbrev PairFrame := PairBatch × FE2 × FE2

def pairColumns (l : Link) (b : Columns14.Internal.Block) (d : FE2) :=
  (List.range' b.offset [b.offset:b.offset+b.width].size).foldl (fun (s : FE2 × Array FE2) j =>
    let u := l.point.getD j 0
    let w := if j < 15 then some (l.weights.getD j 0)
             else if 23 ≤ j ∧ j < 38 then some (l.weights.getD (j-8) 0) else none
    let c := (1+u)*w.getD 1
    let a := match w with | some t => t+u | none => (1:FE2)
    (s.1*c,s.2.map (· * c) ++ s.2.map (· * a))) (d,#[1])

def packPairs (b : Columns14.Internal.Block) (cs : Array FE2) (scale : FE2)
    (ts : PairBatch) (ms : List Nat) :=
  ms.foldl (fun t m => t.push (moved76 b.addr[m]!,m2B scale cs[m]!)) ts

def packStep (l : Link) (rho : FE2) (s : PairFrame) (b : Columns14.Internal.Block) : PairFrame :=
  let v := pairColumns l b s.2.1
  let scale := s.2.2*rho
  (packPairs b v.2 scale s.1 (List.range' 1 [1:b.addr.size].size),v.1,scale)

def packFinish (rho : FE2) (s : Array Bridge.Term × FE2) (i : Nat) :=
  (emitWord s.1 (cell i 2487) (s.2*rho),s.2*rho)

def packLink (l : Link) (rho : FE2) :=
  let s := blocks.toList.foldl (packStep l rho) (#[],1,rho)
  (s.1.push (moved76 (accStart+88),rho*s.2.1),
    ((List.range' 0 [:4].size).foldl (packFinish rho) (#[],s.2.2)).1)

def wordWeight (v : Sponge.View) (a : Nat) :=
  match Bridge.rank (a/2) with
  | none => 0
  | some i =>
    let j := 2*i+a%2
    m2B (v.low j) (v.high (j/256))

def pairDigit (v : Sponge.View) (j : Nat) := v.low j + m2B yUnit (v.low (j+1))

-- This contiguous physical range covers the translated subset stack.
-- A pair straddling a page still needs two separate high factors.
def pairWeight (v : Sponge.View) (digits : Nat → FE2) (a : Nat) :=
  let j := a-9216
  if 393216 ≤ a ∧ a+1 < 547818 ∧ j%256 < 255 then
    m2B (digits (j%256)) (v.high (j/256))
  else wordWeight v a + m2B yUnit (wordWeight v (a+1))

def packedLinkValue (v : Sponge.View) (ts : PairBatch × Array Bridge.Term) :=
  let digits := (Sponge.cache 256 (pairDigit v)).read
  let scale := v.d0 + m2B (FE2.ofK FK.x) v.d1
  let sum := ts.1.foldl (fun acc t => acc + m2B t.2 (pairWeight v digits t.1)) 0
  m2B scale sum + Bridge.aggregate (linkBank v) ts.2.toList

def combined (r : Result) (eq : Equation) :=
  let ry := r.core.wire.ry
  if eq.alphas.size = 12 ∧ 9 ≤ ry.length ∧ regular = true then
    let es := (Sponge.joinedEndpoints r).read
    let u := scalarRow (splitPoint 8 ry)
    let g := scalarGroups ry u
    let rs := rows r
    let digits := (planeDigits rs).read
    let ts := packLink r.link r.rho
    BEEP.sumFour (fun k =>
      let v := Sponge.make eq k
      let d := Sponge.lowPairs v
      let pos := Sponge.parentPositions v
      FaceTwist.applyTwist ((4-k)%4) (sumRangeFE2 32 fun j => Sponge.edgePart v pos d (es j)) +
      FaceTwist.applyTwist ((4-k)%4) (scalars u g v + bitPlanes rs digits v + packedLinkValue v ts))
      eq.lambda dualCoordinates.2.2
  else sponge r eq + Bridge.fastProject eq (physicalTerms r)

end Tile

def projection : Project := fun r eq =>
  Tile.combined r eq

theorem project_append (eq : Equation) (xs ys : List Bridge.Term) :
    Bridge.project eq (xs ++ ys) = Bridge.project eq xs + Bridge.project eq ys := by
  have go (ts : List Bridge.Term) (s : FE2) :
      ts.foldl (fun u t => u + Bridge.coefficient eq t) s = s + Bridge.project eq ts := by
    induction ts generalizing s with
    | nil => simp [Bridge.project]
    | cons t ts ih =>
      unfold Bridge.project
      rw [List.foldl_cons,List.foldl_cons,ih,ih (0 + _),zero_add,add_assoc]
  rw [Bridge.project,List.foldl_append,go ys]
  rfl

def publicReader (matrix : Matrix) := Opening.reader (build matrix projection)

end Trial.Entry.Capture

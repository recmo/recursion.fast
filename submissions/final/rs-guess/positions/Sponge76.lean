import Bridge76
import SpeedRows
import SpeedTwist

namespace Trial.Entry.Capture
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables

namespace Sponge
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- In compact word order a tile contains 128 consecutive pairs. Its
-- low bit is the second dual coordinate. The first selects a limb.
structure View where
  d0 : FE2
  d1 : FE2
  low : Nat → FE2
  high : Nat → FE2
  mirror : Array GatherFactor
  tiles : Array GatherFactor
  streamLow : Array GatherFactor
  streamHigh : Array GatherFactor

def cache (n : Nat) (f : Nat → FE2) : Built (Nat → FE2) :=
  let a := Array.ofFn fun i : Fin n => f i.val
  ⟨fun i => if h : i < n then a[i]'(by simpa [a] using h) else f i⟩

def table (p : List FE2) : Built (Nat → FE2) :=
  if p.length ≤ 8 then
    let a := eqKernelAFB p
    let n := 2^p.length
    ⟨fun i => a.getD (i%n) 0⟩
  else ⟨eqAtFB p⟩

def make (eq : Equation) (t : Nat) : View :=
  let z := FaceTwist.applyTwist t
  let ws := eq.alphas.toList.map z
  let d := z dualCoordinates.1
  let low := (table (z dualCoordinates.2.1 :: (ws.drop 4).take 7)).read
  let col := (table (ws.take 4)).read
  let top := (table (ws.drop 11)).read
  let poly := eq.poly.map z
  let high := (cache 2304 (fun j =>
    m2B (col (j/194)) (m2B (top (j%2)) (poly.getD (j%194/2) 0)))).read
  ⟨1+d,d,low,high,prepareGather 512 low,prepareGather 1500 high,
   prepareGather (17*256) (fun j => low (234+17*(j%256)+j/256)),
   prepareGather (18*8) (fun j => high (2103+j/8+17*(j%8)))⟩

structure Row where
  digit : Nat → FE2
  page : Nat → FE2
  digits : Array GatherFactor
  pages : Array GatherFactor
  col : LaneRow

def row (x : List FE2) (col : LaneRow) : Row :=
  let digit := (table (x.take 8)).read
  let page := (table (x.drop 8)).read
  ⟨digit,page,prepareGather 256 digit,prepareGather 16 page,col⟩

-- Page 14 contributes its lower half only. Rows 2560..3711 are
-- aliases of the last word of the lane.
def tail (r : Row) : FE2 :=
  let pages := sumRangeFE2 4 (fun j => r.page (10+j))
  let full := sumRangeFE2 256 r.digit
  let half := sumRangeFE2 128 r.digit
  m2B pages full + m2B (r.page 14) half

def state (v : View) (r : Row) : Built (Nat → FE2) :=
  let lo := dotGFArr r.digits v.mirror 0 0 256
  let pad := m2B (tail r) (v.low 255)
  ⟨fun l => m2B lo (dotGFArr r.pages v.tiles 0 (10*l) 10) +
    m2B pad (v.high (10*l+9))⟩

-- Previous outputs for the trace and the signature chain. The first
-- seven tiles are complete and the eighth ends at row 2036.
def previous (v : View) (r : Row) : Built (Nat → FE2) :=
  let a := dotGFArr r.digits v.mirror 1 0 255
  let b := m2B (r.digit 0) (v.low 255)
  let full := prepareGather 7 fun j => m2B a (r.page j) + m2B b (r.page (j+1))
  let last := m2B (r.page 7) (dotGFArr r.digits v.mirror 1 0 245)
  let sig := m2B (r.page 9) (dotGFArr r.digits v.mirror 134 133 31)
  ⟨fun l =>
    let j := 1250+10*l
    dotGFArr full v.tiles 0 j 7 + m2B last (v.high (j+7)) +
      m2B sig (v.high (j+9))⟩

-- Restrict one source tile to the span before and after the
-- destination tile boundary. The mirrored table covers both fragments.
def shifted (v : View) (r : Row) (src dst len : Nat) : FE2 :=
  let lo := dst%256
  let hi := dst/256
  let stop := min len (256-lo)
  let a := m2B (v.high hi) (dotGFArr r.digits v.mirror (src%256) lo stop)
  let b := if stop = len then 0 else
    m2B (v.high (hi+1)) (dotGFArr r.digits v.mirror (src%256+stop) (lo+stop) (len-stop))
  m2B (r.page (src/256)) (a+b)

def inputX (v : View) (r : Row) (l : Nat) : FE2 :=
  let base := 573842+450*l
  shifted v r 2038 base 10 + shifted v r 2048 (base+10) 256 +
    shifted v r 2304 (base+266) 183

-- 538602 = 2103*256 + 234. A source row 256*j+i accesses
-- tile 2103+17*j+floor((234+17*i+l)/256). A single dot across the
-- eight possible values of j suffices per offset and endpoint.
def bound (l q : Nat) := min 256 ((256*q+16-(234+l))/17)

def message (v : View) (r : Row) : Built (Nat → FE2) :=
  let w := (cache 18 (fun q => dotGFArr r.pages v.streamHigh 0 (8*q) 8)).read
  let tailScale := m2B (r.page 7) (v.high (2103+17+17*7))
  ⟨fun l =>
    let all := sumRangeFE2 18 fun q =>
      let i := bound l q
      m2B (w q) (dotGFArr r.digits v.streamLow i (256*l+i) (bound l (q+1)-i))
    let off := if l < 14 then 246 else 245
    all - m2B tailScale (dotGFArr r.digits v.streamLow off (256*l+off) (256-off))⟩

def parent (v : View) (r : Row) (w : Array (FE2 × FE2)) : FE2 :=
  let factor := m2B (r.col.seg.getD 0 0) (m2B (r.page 9) (r.digit 183))
  m2B factor (sumRangeFE2 8 fun j =>
    let pair := w.getD j (0,0)
    let weight := m2B pair.1 v.d0 + m2B pair.2 v.d1
    m2B weight (m2B (v.low (181+j/4)) (v.high (1259+10*(j%4)))))

def layer (v : View) (r : Row) (top : Bool) : FE2 :=
  let st := (state v r).read
  let prev := if top then (fun _ => 0) else (previous v r).read
  let msg := if top then (fun _ => 0) else (message v r).read
  let start := if top then 0 else 1
  sumRangeFE2 25 fun l =>
    let c := m2B v.d0 (r.col.left.getD l 0) + m2B v.d1 (r.col.right.getD l 0)
    let states := sumRangeFE2 (6-start) fun m =>
      m2B (r.col.seg.getD (m+start) 0) (st (25*m+l))
    let carry := if top then 0 else
      m2B (r.col.seg.getD 0 0) (prev l + if l < 17 then msg l + inputX v r l else 0)
    m2B c (states+carry)

structure EndpointPair where
  bottom : Row
  top : Row
  mu : FE2
  scale : FE2
  parentWeights : Array (FE2 × FE2)

def endpoints (r : Result) : Built (Nat → EndpointPair) :=
  let sp := r.core.sp
  let cols := lookupBank (fastRows sp)
  let bottom := powerRows (sp.1.point.take 12).toArray
  let top := powerRows (sp.2.point.take 12).toArray
  let ms := powerRows #[r.core.μ]
  let ps := powerRows (sp.1.weights.extract 8 520)
  let rows : Array EndpointPair := Array.ofFn fun k : Fin 32 =>
    let p := ps.getD k.val #[]
    let pairs := Array.ofFn fun i : Fin 8 => RowSpeed.lane p (64*i.val)
    ⟨row (bottom.getD k.val #[]).toList (cols k).1,
      row (top.getD k.val #[]).toList (cols k).2,
      (ms.getD k.val #[]).getD 0 0,r.core.state.weights k,pairs⟩
  ⟨fun k => rows[k%32]'(by simp [rows]; omega)⟩

def part (v : View) (e : EndpointPair) : FE2 :=
  m2B e.scale (layer v e.bottom false + parent v e.bottom e.parentWeights +
    m2B e.mu (layer v e.top true))

end Sponge

def sponge : Project := fun r eq =>
  let es := (Sponge.endpoints r).read
  BEEP.sumFour (fun t =>
    let v := Sponge.make eq t
    FaceTwist.applyTwist ((4-t)%4) (sumRangeFE2 32 fun k => Sponge.part v (es k)))
    eq.lambda dualCoordinates.2.2

end Trial.Entry.Capture

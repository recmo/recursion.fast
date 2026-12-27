import MBPLanes
import MBPWire

namespace Packed674.Columns14.Internal.MBP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables
set_option autoImplicit false

-- Band-major order. The last band only has lanes 0 through 7.
private def offsets := Array.ofFn fun i : Fin 1352 =>
  1024 * (back (tile (i.val%14) (i.val/14))).getD 0

/-- Transcript-only representation of the center matrix. Its entry (t,256*k+q)
is scale * sum_u dual[u] * inverseTwist k (weight[offset[t]+4*q+u]).
All four conjugates use the same factors. -/
def build (r : Packed674.Compact.Result) (e : Extra) : Ready × Moved × Array (Array GatherFactor) :=
  let t := fastBuild r.sp r.wire r.μ r.state.weights (lookupBank (fastRows r.sp))
  (t,residual r e (addInputs t (Array.replicate 2097152 0)))

-- Left transitions read lane bits 1,2,3 then 0, suppressing the dead prefix 111.
private def left (eq : Equation) : Array FE2 :=
  let pairs := eqKernelAFB ((eq.alphas.toList.drop 1).take 2)
  let b := eq.alphas.getD 3 0
  let upper := Array.ofFn fun i : Fin 7 =>
    m2B (pairs.getD (i.val%4) 0) (if i.val < 4 then 1+b else b)
  let a := eq.alphas.getD 0 0
  let lanes := Array.ofFn fun i : Fin 14 =>
    m2B (upper.getD (i.val/2) 0) (if i.val%2 == 0 then 1+a else a)
  Array.ofFn fun t : Fin 1352 =>
    m2B (lanes.getD (t.val%14) 0) (eq.poly.getD (t.val/14) 0)

-- The right transitions read the eight row bits from the outside in.
-- Move the inverse automorphism through each dot product to pay for
-- it once per output and conjugate. sumFour fuses the lambda transition.
def applyMatrix (matrix : Ready × Moved × Array (Array GatherFactor)) (eq : Equation) : FE2 := Id.run do
  let l := left eq
  let rows := eqKernelAFB (eq.alphas.toList.drop 4)
  let dual := eqKernelAFB [dualCoordinates.1,dualCoordinates.2.1]
  let rhs := Array.ofFn fun j : Fin 4096 =>
    let i := j.val
    FaceTwist.applyTwist (i/1024)
      (m2B (rows.getD (i/4%256) 0) (dual.getD (i%4) 0))
  let right := prepareGather 4096 fun i => rhs.getD i 0
  let (a,b) := stateFactors matrix.1 rhs
  let moved := Array.ofFn fun k : Fin 4 => dotGFArr matrix.2.1.low right 0 (1024*k.val) 1024
  let mut total : FE2 := 0
  for t in [:1352] do
    let base := offsets.getD t 0
    let j := base/1024
    let rem := matrix.2.2.getD j #[]
    let v := BEEP.sumFour (fun k =>
      let state := if j < 750 then
        dotGFArr a b (128*(j/5)) (640*k+64*(j%5)) 64 +
        dotGFArr a b (128*(j/5)+64) (640*k+320+64*(j%5)) 64 else 0
      let wire := if 768 ≤ j && j < 1472 then
        m2B (matrix.2.1.high.getD (j-768) 0) (moved.getD k 0) else 0
      let extra := if rem.isEmpty then 0 else dotGFArr rem right 0 (1024*k) 1024
      FaceTwist.applyTwist ((4-k)%4) (state + wire + extra))
      eq.lambda dualCoordinates.2.2
    total := total + m2B (l.getD t 0) v
  return total

def evaluate (r : Packed674.Compact.Result) (e : Extra) (eq : Equation) : FE2 :=
  applyMatrix (build r e) eq

end Packed674.Columns14.Internal.MBP

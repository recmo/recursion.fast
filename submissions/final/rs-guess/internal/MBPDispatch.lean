import SpeedMatrix
import SpeedFront
import MBPProjection
import PrivateDispatch

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.Bip Packed674.Wire Columns14.Reader Trial
open Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

-- Run independently from timing. Reuse exactly one transcript-dependent
-- matrix for the signed opening, corner cases, and dense perturbations.
private def comparePoints (r : Packed674.Compact.Result) (e : Extra) (eq : Equation) : Bool := Id.run do
  let mat := MBP.build r e
  if MBP.applyMatrix mat eq != eq.required || together r e eq != eq.required then return false
  for i in [:16] do
    let a := eq.alphas.getD (i%12) 0
    let pt := Array.ofFn fun j : Fin 12 =>
      if i < 8 then (if (i*521).testBit j.val then (1 : FE2) else 0)
      else a + eq.alphas.getD ((j.val+i)%12) 0
    let poly := Array.ofFn fun j : Fin 97 =>
      if i < 8 then (if j.val == (if i == 0 then 96 else 13*i) then (1 : FE2) else 0)
      else eq.poly.getD ((j.val+7*i)%97) 0
    let q := { eq with alphas := pt, poly, lambda := if i == 0 then 0 else if i == 1 then 1 else a }
    if MBP.applyMatrix mat q != together r e q then return false
  return true

def matrixAfter (check : Bool) (stmt : Digest) (token front : ByteArray) (c : Packed674.Wire.Cursor)
    (initial : Digest × Array Sample) : OProg Bool :=
  afterWith (Unified.Terminal.liveOk && checkedData.1 && V.flagB) (fastCapture fastMatrix stmt)
    (fun r e => (r.outputs (headerView front)).1 + e.target)
    (fun r e eq => r.sp.1.point.length == 15 && r.sp.2.point.length == 15 &&
       eq.alphas.size == 12 && decide (97 ≤ eq.poly.size) &&
       (if check then comparePoints r e eq else MBP.evaluate r e eq == eq.required))
    token front c initial

def matrixTrial (check : Bool) (token : ByteArray) (vk stmt : Digest) (pi : ByteArray) : OProg Bool :=
  if pi.size < 17296 then .ret false else
  match expand pi with
  | some front =>
    let hdr := front.extract 0 120
    if Lvm.digestAt hdr 24 == stmt && Lvm.digestAt hdr 56 == Lvm.zeroDigest &&
        Lvm.digestAt hdr 88 == vk then
      .query q0Q fun a =>
      .query (Lvm.digestBytes a ++ hdr.extract 0 56) fun st =>
      let cursor : Packed674.Wire.Cursor :=
        { pi := pi, st, k := packedSize, path := packedSize+13768 }
      ((trialSeed .first).run.run cursor).bind fun r =>
        match r.1 with
        | some initial => matrixAfter check stmt token front r.2 initial
        | none => .ret false
    else .ret false
  | _ => .ret false

def matrixVerify (check : Bool) (vk stmt : Digest) (pi : Proof) : OProg Bool :=
  let packed := unpackHeader vk stmt pi
  if packed.size < omitted + 32 then .ret false else
  let tag := packed.extract omitted (omitted+32)
  let placeholder := tag ++ ByteArray.mk (Array.replicate 112 0)
  match Trial.decode packedSize (spliceShared packed placeholder 32) with
  | none => .ret false
  | some logical => limit qVlvm (matrixTrial check tag vk stmt logical)


end Packed674.Columns14.Internal

namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Inner4Ary.XDesc
open Packed674.Machine Lvm.Bip Lvm6.CombinedCert Lvm6.CompactB Lvm.Nb
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

def matrixDispatch (check : Bool) : SProg := fun vk c pi =>
  if Cert.isB pi then
    if V.flagB = true ∧ 0 < pi.size ∧ layout vk c pi = true then Internal.matrixVerify check vk c pi
    else .ret false
  else Unified.dispatch vk c pi

end Packed674.Columns14.PrivateEntry

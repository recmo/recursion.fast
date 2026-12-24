import PackedClaim
import CompactBVerify
import Subfield32TwinVTwBFast
import Lvm6VPhiInner4

namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB

-- Header bytes 1..6 followed by 120 bytes after the data give 1008 bits.
-- Keep #674's 20-bit ring nonce. Six unused high bits must vanish.
def packedSize := 6224
def dataEnd := 6104
def logicalSize := 7256

def schedule : List Lvm6.V.Item :=
  spongePartB P17B ++ P17B.subT.typed ++ P17B.subT.bus ++ ringPartB P17B

set_option maxRecDepth 10000 in
theorem layout : Lvm6.hdrLen P17B = 840 ∧
    840 + V.bytesOf [] schedule = logicalSize := by decide

def expand (pi : ByteArray) : Option ByteArray := do
  guard (pi.size ≥ packedSize)
  guard (pi[0]! == 0x53 && pi[7]! == 3 && pi[packedSize-1]! < 4)
  let stream := pi.extract 1 7 ++ pi.extract dataEnd packedSize
  let mut out := ByteArray.mk Cert.magicB.toArray
  out := pushU64LE (pushU64LE out 1) 131072
  out := out ++ pi.extract 8 824
  let mut off := 824
  let mut bit := 0
  for (tag,n) in frontSpec.extract 6 268 do
    if tag == 0 then
      out := out ++ pi.extract off (off+8*n)
      off := off+8*n
    else
      guard (tag = 3)
      out := pushU64LE out (extractBitsU64 stream bit n)
      bit := bit+n
  guard (off = dataEnd ∧ bit = 1002 ∧ out.size = logicalSize)
  return out

-- The two OOD claims belonged to the old commitment. Batch only the
-- Frobenius and typed claims after the six new seed answers.
open Lvm6.Subfield32.Fast
open Lvm6.Tower32 (betaFE2)

def factored (sp : VBMulti.SpPairBF) (o : OutBF) (μ : FE2) (f g : List FE2)
    (r : FE2) : Dot7 := fun lo hi s sa =>
  let frob := frobDot7Fact sp o μ f g lo hi s sa
  let reg := regTotalDot7_20 o.ry o.c0 o.c1 lo.tail hi (eqKernelAFB hi) s sa
  (1 + betaFE2 + lo.headD 0) * reg + r * frob

def frontClaim (x : Hdr) : VF (FE2 × Dot7) :=
  VF.bind (VBMulti.fSpCaller6MultiBF 12) fun sp =>
  VF.bind (fTypedProgBBDHdr pbPure4 pbLeaf4 onesPure4 onesLeaf4 ksConstPiecesPure4
    ksConstPiecesLeaf4 phiFastInner4Pair phiFastInner4PairG x) fun o =>
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ + 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind fSample fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun ds =>
  VF.guard (powHeadT Params17BS.batchT ds) <|
  let r := ringOutB1F ds
  let fb := frobBundleOfF (sp.sp1,sp.sp2) o μ ts
  let cl := claimOfBHF fb (tyFfastB x o) r
  let dot := factored sp o μ r.1.1 r.1.2 r.2
  VF.pure (cl.v,dot)

def finishFactored (target : FE2) (dot : Dot7) (c : Wire.Cursor)
    (initial : Digest × Array Sample) : OProg Bool :=
  ((Wire.opening target initial).run.run c).bind fun result =>
    match result.1 with
    | some (_,eq) => .ret (projectWith dot eq == eq.required)
    | none => .ret false

def afterSeed (front : ByteArray) (c : Wire.Cursor) (initial : Digest × Array Sample) :
    OProg Bool :=
  let ns : NS := ⟨840,c.pending,c.st,[],[],[],0⟩
  driveN front [] schedule ns fun last =>
    if last.off != front.size || !last.buf.isEmpty then .ret false else
    let x := hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)
    match frontClaim x front last.acc.reverse with
    | some ((target,dot),[]) => finishFactored target dot { c with st := last.st, pending := last.buf } initial
    | _ => .ret false

def verify (vk stmt : Digest) (pi : ByteArray) : OProg Bool :=
  match expand pi with
  | none => .ret false
  | some front =>
    let hdr := front.extract 0 840
    if hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk stmt hdr then
      .query q0Q fun a =>
      .query (Lvm.digestBytes a ++ hdr) fun st =>
      ((Wire.seed .first).run.run { pi, st, k := packedSize }).bind fun r =>
        match r.1 with
        | some initial => afterSeed front r.2 initial
        | none => .ret false
    else .ret false
end Packed674.Front

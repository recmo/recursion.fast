import CompactBVerify
import ShortFrontBDef

namespace Packed674.Unified.Codec
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

def typed : List Lvm6.V.Item :=
  Lvm6.V.rep 20 [.G 1] ++ Lvm6.V.rep 20 (rnd 2 2) ++ [.E 3, .G 2] ++
    Lvm6.V.rep 21 (rnd 2 2) ++ [.E 1]

def body : Array (Nat × Nat) :=
  frontSpec.extract 6 157 ++
    ((List.replicate 20 (3,6)) ++ List.flatten (List.replicate 20 [(0,4),(3,7)]) ++
      [(0,6),(3,7)] ++ List.flatten (List.replicate 21 [(0,4),(3,7)]) ++
      [(0,2),(3,7),(0,62),(3,20)]).toArray

def schedule : List Lvm6.V.Item :=
  spongePartB P17B ++ typed ++ P17B.subT.bus ++ ringPartB P17B

def packedSize := 6208
def dataEnd := 6088
def logicalSize := 7224

theorem layout : Lvm6.hdrLen P17B = 840 ∧
    840 + V.bytesOf [] schedule = logicalSize ∧ body.size = 259 ∧
    (body.toList.map (fun x => if x.1 = 0 then 8*x.2 else 0)).sum + 824 = dataEnd ∧
    (body.toList.map (fun x => if x.1 = 3 then x.2 else 0)).sum = 989 := by decide +kernel

def expand (pi : ByteArray) : Option ByteArray := do
  guard (pi.size ≥ packedSize)
  guard (pi[0]! == 0x53 && pi[7]! == 3 && pi[packedSize-3]! < 32 && pi[packedSize-2]! == 0 && pi[packedSize-1]! == 0)
  let stream := pi.extract 1 7 ++ pi.extract dataEnd packedSize
  let mut out := ByteArray.mk Cert.magicB.toArray
  out := pushU64LE (pushU64LE out 1) 131072
  out := out ++ pi.extract 8 824
  let mut off := 824
  let mut bit := 0
  for (tag,n) in body do
    if tag == 0 then
      out := out ++ pi.extract off (off+8*n)
      off := off+8*n
    else
      guard (tag = 3)
      out := pushU64LE out (extractBitsU64 stream bit n)
      bit := bit+n
  guard (off = dataEnd ∧ bit = 989 ∧ out.size = logicalSize)
  return out
end Packed674.Unified.Codec

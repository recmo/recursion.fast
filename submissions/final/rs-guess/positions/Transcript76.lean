import Front76
import PrivateVerifier

namespace Trial.Entry.Transcript
open RecursionFast Lvm Lvm6.V Lvm6.CompactB
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

-- The two short transports preserve all advice fields. The low six
-- marker bits are payload. Relocated path bits are not nonce bits.
def shorten (drop : Nat) (xs : List (Nat × Nat)) :=
  (xs.foldl (fun (s : Nat × Array (Nat × Nat)) (x : Nat × Nat) =>
    let width := if 8 ≤ s.1 ∧ s.1 < 93 then x.2-drop else x.2
    (if x.2 = 0 then s.1 else s.1+1, s.2.push (x.1,width))) (0,#[])).2.toList

def short2 := shorten 2 slots
def short3 := shorten 3 slots

theorem widths :
    (short2.map Prod.snd).sum = 510 ∧ (short3.map Prod.snd).sum = 425 ∧
    short2.map Prod.fst = slots.map Prod.fst ∧ short3.map Prod.fst = slots.map Prod.fst ∧
    short2.take 8 = slots.take 8 ∧ short3.take 8 = slots.take 8 ∧
    (slots.map Prod.fst).sum = 230 ∧
    [slots,short2,short3].all (fun xs =>
      (xs.filter fun x => x.2 != 0).length == 94) = true := by decide +kernel

def front (vk c : Digest) (w : Proof) : Option ByteArray := do
  guard (w.size ≥ Initial.frontEnd)
  let pi := unpackHeader vk c w
  let marker := pi[packedSize-1]!
  if marker == 0 then return ← Packed674.Columns14.Internal.expand pi
  let tag := marker >>> 6
  guard (tag != 0 && w.size ≥ 19638 && pi[0]! == 0x53 && pi[7]! == 3)
  let triple := tag == 1
  let ns := pi.extract 1 7 ++ pi.extract dataEnd packedSize
  -- With three bits removed the nonce stream ends at bit 425.
  -- Bit positions 425..429 must be zero; bits 430..431 belong to the tail.
  guard (!triple || extractBitsU64 ns 425 5 == 0)
  let mut out := ByteArray.mk Lvm6.Cert.magicB.toArray ++ bytes 8 1 ++ bytes 8 131072
  out := out ++ pi.extract 8 104
  let mut off := 104
  let mut bit := 0
  for (n,width) in (if triple then short3 else short2) do
    if n != 0 then
      out := out ++ pi.extract off (off+16*n)
      off := off+16*n
    if width != 0 then
      out := pushU64LE out (extractBitsU64 ns bit width)
      bit := bit+width
  guard (off = dataEnd ∧ bit = (if triple then 425 else 510) ∧ out.size = logicalSize)
  return out

abbrev Tail := Digest → Digest → Proof → Array Nat → Array Nat →
  Initial.Data → ByteArray → NS → OProg Bool

def start (s : Initial.Data) : NS := ⟨120,s.pending,s.state,[],[],[],0⟩

-- Use the very same shared-sumcheck driver as the private entry.
-- Its final .G 0 requires the extra fractional threshold below.
def finish (k : NS → OProg Bool) (t : NS) : OProg Bool :=
  if t.off = logicalSize ∧ t.buf.isEmpty = true ∧
     Packed674.Layer.little (digestBytes t.st) 16 8 < 1350901668993603 then
    k t
  else .ret false

def after (k : Tail) : Initial.Tail := fun vk c w a b s =>
  match front vk c w with
  | none => .ret false
  | some f => driveN f [] schedule (start s) (finish (k vk c w a b s f))

def reader (k : Tail) := Initial.reader (after k)

theorem accepted {k : Tail} {vk c : Digest} {pi : Proof} {L : Log}
    (ok : (terminal true (reader k) vk c pi).runLog L = some true) :
    let w := pi.extract 0 (pi.size-59)
    ∃ p s f, Initial.recover c pi L = some (p,s) ∧
      p.left.size = 7 ∧ p.right.size = 4 ∧ front vk c w = some f ∧
      (driveN f [] schedule (start s)
        (finish (k vk c w p.left p.right s f))).runLog L = some true := by
  obtain ⟨p,s,hp,ha,hb,h⟩ := Initial.recover_complete ok
  unfold after at h
  split at h
  · simp [OProg.runLog] at h
  · exact ⟨p,s,_,hp,ha,hb,by assumption,h⟩

end Trial.Entry.Transcript

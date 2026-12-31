import Transcript76

namespace Trial.Entry.Transport
open RecursionFast Lvm Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def l1 := 3864 + 1264 + 14*256
def l2 := l1 + 1032 + 11*256
def paths := l2 + 2448 + 9*240
def tagAt := l2 + 824 + 64*16
def offsets : List Nat :=
  [32,200,384,600,832,1048,1152,1256].map (3864+·) ++
  [0,168,368,584,816,920,1024].map (l1+·) ++
  [0,168,368,584,816,2440].map (l2+·)

theorem layout :
    l1 = 8712 ∧ l2 = 12560 ∧ paths = 17168 ∧ tagAt = 14408 ∧
    offsets.length = Recovered.widths.length ∧ Recovered.widths.sum = 384 ∧
    offsets.length*8 + 14*64 - 48 = 1016 ∧
    Initial.table+96 = 5320 ∧ 5320 + 13*256 + 64 = l1 ∧
    (offsets.zip (offsets.drop 1 ++ [paths])).all (fun (i,j) =>
      i+8 ≤ j && (i+8 ≤ 5320 || l1 ≤ i) && (i+8 ≤ tagAt || tagAt+144 ≤ i)) = true := by
  decide +kernel

def zeros (n : Nat) := ByteArray.mk (Array.replicate n 0)

-- The shared transcript consumes the front separately. Only the body
-- (offset 3864 onwards) of the returned buffer is meaningful.
def restore (w : Proof) : Option ByteArray := do
  guard (3768 ≤ w.size ∧ w.size ≤ 2^20)
  let mode := w[3767]! >>> 6
  if mode == 0 then return w
  guard (19638 ≤ w.size)
  let high := if mode == 2 then 0 else 16
  let boundary := 3767 - (if mode == 1 then 32 else 22)
  let body := w.extract 0 4872 ++ zeros high ++ w.extract (4872+high) w.size
  return (body ++ w.extract 4872 (4872+high) ++ w.extract (boundary+1) 3767).push
    ((w[boundary]! &&& (192 : UInt8)) ||| (w[3767]! &&& (63 : UInt8)))

-- For mode 3, check whether removing a third bit would also have worked.
def fitsThree (w : Proof) : Bool := Id.run do
  let ns := w.extract 1 7 ++ w.extract 3688 3768
  let mut bit := 0
  for ((_,n),(_,m)) in Transcript.short2.zip Transcript.short3 do
    if n > m && extractBitsU64 ns (bit+m) 1 != 0 then return false
    bit := bit+n
  return true

-- pack tries 48, 38, then 22 bytes saved. Unpacked packets skip repacking.
def preferred (w : Proof) (size : Nat) : Bool :=
  let mode := w[3767]! >>> 6
  if mode == 0 then true
  else if size > 2^20 then false
  else if mode == 2 then size < 19638+38 || w.extract 4872 4888 != zeros 16
  else if mode == 3 then size < 19638+48 || !fitsThree w
  else true

structure Opening where
  tag : ByteArray
  data : ByteArray

def decode (w : Proof) : Option Opening := do
  let raw ← restore w
  guard (preferred w raw.size)
  let pos := tagAt-96
  guard (pos+32 ≤ raw.size ∧ paths ≤ raw.size+208)
  let pi := zeros 96 ++ raw.extract 0 pos ++ zeros 144 ++ raw.extract (pos+32) raw.size
  let mut out := pi
  let mut bit := 0
  let table := pi.extract 5320 5368
  for (i,n) in offsets.zip Recovered.widths do
    out := out ++ pi.extract i (i+8)
    let word := pushU64LE ByteArray.empty (extractBitsU64 table bit n)
    out := word.copySlice 0 out i 8
    bit := bit+n
  for j in [:14] do
    let atRow := 5320+256*j
    out := out ++ pi.extract (atRow + if j == 0 then 48 else 0) (atRow+64)
    out := (zeros 64).copySlice 0 out atRow 64
  guard (out.size = raw.size+1224 ∧ bit = 384)
  return ⟨raw.extract pos (pos+32), out⟩

def reader (k : Opening → Transcript.Tail) : Reader :=
  Initial.reader fun vk c w a b s =>
    match decode w with
    | none => .ret false
    | some o => Transcript.after (k o) vk c w a b s

open Lvm6.V Packed674.Columns14.Internal in
theorem decoded {k : Opening → Transcript.Tail} {vk c : Digest} {pi : Proof} {L : Log}
    (ok : (terminal true (reader k) vk c pi).runLog L = some true) :
    let w := pi.extract 0 (pi.size-59)
    ∃ o p s f, decode w = some o ∧ Initial.recover c pi L = some (p,s) ∧
      p.left.size = 7 ∧ p.right.size = 4 ∧ Transcript.front vk c w = some f ∧
      (driveN f [] schedule (Transcript.start s)
        (Transcript.finish (k o vk c w p.left p.right s f))).runLog L = some true := by
  obtain ⟨p,s,hp,ha,hb,h⟩ := Initial.recover_complete ok
  split at h
  · simp [OProg.runLog] at h
  · rename_i o ho
    unfold Transcript.after at h
    split at h
    · simp [OProg.runLog] at h
    · rename_i f hf
      exact ⟨o,p,s,f,ho,hp,ha,hb,hf,h⟩

end Trial.Entry.Transport

import TrialReader
import BitWire

namespace Packed674.Columns14.BitPaths
open RecursionFast Lvm Lvm.Bip Lvm6.CompactB Packed674.Wire Columns14.Reader
open Trial (depth sites leaf queries trialDraw trialFolds trialSeed)
set_option autoImplicit false

def width (l : Layer) (id : Nat) : Nat :=
  if id = 1 then 256
  else (BitLabels.widths1841.getD l.idx []).getD (depth l - id.log2) 248

def header (l : Layer) (id : Nat) : ByteArray :=
  let tag := if id ≥ sites l then 160 else 128
  ⟨(hdr5Bytes (tag + (256 - width l id)).toUInt8 (l.idx * 2^29 + id)).toArray⟩

def trim (w : Nat) (d : Digest) : ByteArray :=
  let bytes := digestBytes d
  let shift := UInt64.ofNat (256-w)
  pushU64LE (bytes.extract 0 24) ((getLE64U64 bytes 24 >>> shift) <<< shift)

def pair (l : Layer) (id : Nat) (a b : Digest) : ByteArray :=
  let w := width l (2*id)
  trim w a ++ trim w b ++ header l id

-- extractBitsU64 needs a strictly sub-word width.
def wordAt (buf : ByteArray) (k : Nat) :=
  extractBitsU64 buf k 32 + (extractBitsU64 buf (k+32) 32 <<< 32)

def sibling (w j : Nat) (xs : Layer.Live) (buf : ByteArray) (k : Nat) :
    Option (Digest × Layer.Live × Nat) := do
  if let (u,h) :: rest := xs then
    if u = j then return (h,rest,k)
  guard (229 ≤ w ∧ w ≤ 248 ∧ k+w ≤ buf.size*8)
  let a := pushU64LE ByteArray.empty (wordAt buf k)
  let b := pushU64LE a (wordAt buf (k+64))
  let c := pushU64LE b (wordAt buf (k+128))
  let high := extractBitsU64 buf (k+192) (w-192) <<< UInt64.ofNat (256-w)
  return (Lvm.digestAt (pushU64LE c high) 0,xs,k+w)

def finish (buf : ByteArray) (k : Nat) : Option Nat := do
  let endByte := (k+7)/8
  guard (endByte ≤ buf.size && extractBitsU64 buf k (8*endByte-k) == 0)
  return endByte

/-- The layer ends at the next byte boundary and all unused bits must be zero. -/
theorem finish_iff (buf : ByteArray) (k stop : Nat) :
    finish buf k = some stop ↔
      stop = (k+7)/8 ∧ stop ≤ buf.size ∧ extractBitsNat buf k (8*stop-k) = 0 := by
  have hw : 8*((k+7)/8)-k < 64 := by omega
  have eq : extractBitsU64 buf k (8*((k+7)/8)-k) = 0 ↔
      extractBitsNat buf k (8*((k+7)/8)-k) = 0 := by
    rw [← UInt64.toNat_inj, extractBitsU64_toNat _ _ _ hw]
    rfl
  by_cases h : stop = (k+7)/8
  · subst stop
    simp [finish, guard, eq]; split <;> simp_all
  · simp [finish, guard, h]; split <;> simp [Ne.symm h]

def ascend (l : Layer) (root : Digest) (buf : ByteArray) :
    Nat → Layer.Live → Nat → OProg (Option Nat)
  | _, [], _ => .ret none
  | 0, _, _ => .ret none
  | n+1, (i,d) :: xs, k =>
    if i = 1 then .ret (if xs.isEmpty && d == root then finish buf k else none)
    else
      let even := i % 2 == 0
      match sibling (width l i) (if even then i+1 else i-1) xs buf k with
      | none => .ret none
      | some (s,rest,k') =>
        .query (if even then pair l (i/2) d s else pair l (i/2) s d) fun h =>
          match Layer.insert (i/2) h rest with
          | none => .ret none
          | some ys => ascend l root buf n ys k'

end Packed674.Columns14.BitPaths

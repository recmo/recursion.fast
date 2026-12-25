"""Generate CompactColumns.lean from eliminate.py's keep and recovery tables."""
from pathlib import Path
import struct
import sys


def encode(data):
    keep = (data / "keep.bin").read_bytes()
    lookup = {y: i for i, (y,) in enumerate(struct.iter_unpack("<I", keep))}
    recovery = (data / "recover.bin").read_bytes()
    pivot = {y: [lookup.get(j, j) for j in (a, b) if j != 0xffffffff]
             for y, a, b in struct.iter_unpack("<III", recovery)}
    for page in [*range(17), *range(48, 53)]:
        for i in range(16384):
            y = page * 16384 + i
            if y in lookup:
                yield "k"
            else:
                rhs = pivot.get(y, [])
                if any(j >= 2**21 for j in rhs):
                    raise ValueError(f"column out of range at {y}")
                yield str(len(rhs)) + "".join(f"{j:06x}" for j in rhs)


if len(sys.argv) != 3:
    sys.exit("usage: compact_columns.py DATA_DIR OUTPUT.lean")
data, out = map(Path, sys.argv[1:])
buf = "".join(encode(data))
parts = ['"' + buf[i:i+8192] + '"' for i in range(0, len(buf), 8192)]
out.write_text('''import CompactMatrix

namespace Packed674.Compact
open Lvm.Typed LeanVM.Parameters
set_option autoImplicit false

/- Each source cell is either retained (k) or the sum of zero, one or two
   columns. References use six hex digits and already name final columns.
   The same substitution defines the checked table and the restored witness. -/
private def encoded : ByteArray := (String.join [
'''+',\n'.join(parts)+''']).toUTF8

private def operand (b : ByteArray) (i : Nat) : Nat := Id.run do
  let mut n := 0
  for j in [:6] do
    let x := b[i+j]!.toNat
    n := n*16 + if x < 97 then x-48 else x-87
  return n

private def decode (b : ByteArray) : Array (List Nat) := Id.run do
  let mut out := Array.emptyWithCapacity (22*16384)
  let mut next := 0
  let mut off := 0
  for _ in [:22*16384] do
    let tag := b[off]!
    off := off+1
    if tag == 107 then
      out := out.push [next]
      next := next+1
    else if tag == 49 then
      out := out.push [operand b off]
      off := off+6
    else if tag == 50 then
      out := out.push [operand b off,operand b (off+6)]
      off := off+12
    else out := out.push []
  return out

private def table := decode encoded

def columns (y : Nat) : List Nat :=
  if y < 17*16384 ∨ 48*16384 ≤ y ∧ y < 53*16384 then
    (table.getD (if y < 17*16384 then y else y-31*16384) []).map (· % 2^yVars)
  else [y]

theorem columns_fit (i : Nat) (hi : i < 2^yVars) (j : Nat) (hj : j ∈ columns i) :
    j < 2^yVars := by
  unfold columns at hj
  split at hj
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    exact Nat.mod_lt _ (by decide)
  · simpa only [List.mem_singleton.mp hj] using hi

theorem public_columns (i : Nat) (hi : 2^20 ≤ i) : columns i = [i] :=
  ite_eq_right (by omega)

end Packed674.Compact
''')

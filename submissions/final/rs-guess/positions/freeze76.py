"""Emit a pure Lean verifier configuration from matrix_fixture76.py output."""
from pathlib import Path
import argparse


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("template", type=Path)
    parser.add_argument("lean", type=Path)
    args = parser.parse_args()
    data = args.template.read_bytes()
    if len(data) != 3460456:
        parser.error("unexpected template length")
    args.lean.write_text(f'''import Template76

namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T

private def digit (b : UInt8) : UInt8 :=
  if b < 97 then b - 48 else b - 87

private def unpackHex (s : String) : ByteArray := Id.run do
  let bytes := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (bytes.size / 2)
  for i in [:bytes.size / 2] do
    out := out.push (16 * digit bytes[2*i]! + digit bytes[2*i+1]!)
  return out

def fixedPlan : Option Checked := validate (unpackHex "{data.hex()}")

def fixedV := Vwith (program fixedPlan)

theorem fixedBound (vk c : Digest) (pi : Proof) (H : ByteArray → Digest) :
    ((fixedV vk c pi).queries H).length ≤ 16384 :=
  bound fixedPlan vk c pi H

end Trial.Entry.Public
''')


if __name__ == "__main__":
    main()

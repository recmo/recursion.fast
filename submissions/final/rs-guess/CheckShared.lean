import SharedCompact

open Packed674.Columns14.SharedLayout

-- Use the fixture emitted by shared_codec.rs. Exercise every spare bit.
def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD "."
  let packed ← IO.FS.readBinFile (dir / "packed.bin")
  let logical ← IO.FS.readBinFile (dir / "logical.bin")
  unless expand packed == some logical do
    throw <| IO.userError "shared expansion differs from the native codec"
  unless (expand (packed.extract 0 (packedSize-1))).isNone do
    throw <| IO.userError "short shared front accepted"
  for bit in [659:688] do
    let i := dataEnd + (bit-48)/8
    let bad := packed.set! i (packed[i]! ||| (1 <<< UInt8.ofNat (bit%8)))
    unless (expand bad).isNone do
      throw <| IO.userError s!"nonzero padding bit {bit} accepted"
  IO.println s!"Shared front {packed.size} bytes, logical {logical.size} bytes, padding rejected"

import ColumnWire

open Packed674.Columns14.Wire

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  let compact ← IO.FS.readBinFile (dir ++ "/compact.bin")
  let logical ← IO.FS.readBinFile (dir ++ "/logical.bin")
  for n in [0,5800] do
    let pre := ByteArray.mk (Array.replicate n 0x53)
    unless decode n (pre ++ compact) == some (pre ++ logical) do
      throw (IO.userError s!"wire mismatch with {n} front bytes")
    unless (decode n (pre ++ compact.extract 0 13767)).isNone do
      throw (IO.userError "accepted truncated fixed fields")
  IO.println s!"Matched {logical.size} logical bytes from {compact.size} compact bytes."

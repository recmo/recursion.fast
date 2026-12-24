import RecursionFast.Badge
import UnifiedDispatch

open RecursionFast Packed674.Unified

/-- Exercise the new dispatch directly on a runner-format checkpoint. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected stream directory"
  let some vk := RFBadge.parseHex32 (← IO.FS.readFile (dir ++ "/vk.hex")).trimAscii.toString
    | throw <| IO.userError "bad key"
  let stmts ← IO.FS.readBinFile (dir ++ "/statements")
  unless stmts.size ≥ 15 * 32 do throw <| IO.userError "short statement stream"
  let a := readDigestAt stmts (14 * 32)
  let c := readDigestAt stmts (13 * 32)
  let some p := RFBadge.parseSigned (← IO.FS.readBinFile (dir ++ "/proof-15.bin"))
    | throw <| IO.userError "bad signed proof"
  unless p.tr.isEmpty && Lvm.T.accV dispatch vk a p && !(Lvm.T.accV dispatch vk c p) do
    throw <| IO.userError "checkpoint acceptance mismatch"
  IO.println s!"extended dispatch accepted step 15 and rejected step 14 for the same {p.π.size}-byte proof"

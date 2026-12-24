import RecursionFast.Badge
import UnifiedDispatch

open RecursionFast Packed674.Unified

/-- Check the intermediate driver output against the independently generated
    runner statements, the stream key and the full extended dispatch. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected signed stream directory"
  let some vk := RFBadge.parseHex32 (← IO.FS.readFile (dir ++ "/vk.hex")).trimAscii.toString
    | throw <| IO.userError "invalid key"
  let stmts ← IO.FS.readBinFile (dir ++ "/statements")
  let n := stmts.size / 32
  unless n ≥ 4 && n*32 = stmts.size do throw <| IO.userError "invalid statement stream"
  let a := readDigestAt stmts ((n-2)*32)
  let f := readDigestAt stmts ((n-1)*32)
  let file ← IO.FS.readBinFile (dir ++ "/proof-" ++ toString n ++ ".bin")
  let some j := RFBadge.parseSigned file | throw <| IO.userError "malformed signed proof"
  let some h := Packed674.Unified.parse j.π | throw <| IO.userError "malformed packet"
  unless j.π.size = 166408 && j.tr.length = 1585 && file.size = 450199 &&
      h.A == a && h.vk == vk && nodeStmt a h.B == f do
    throw <| IO.userError "unexpected packet shape, key or statements"
  unless Lvm.T.accV dispatch vk a j && Lvm.T.accV dispatch vk h.B j do
    throw <| IO.userError "intermediate packet rejected"
  if Lvm.T.accV dispatch vk f j then throw <| IO.userError "accepted intermediate as terminal"
  IO.println s!"Step {n} accepted the signed packet for A and B and rejected F."

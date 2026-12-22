import RecursionFast.Badge
import Solution
/- Development-only execution check against the staged submission. -/
open RecursionFast

example : Challenge.submission =
    Packed674.Machine.candidate Packed674.Machine.packedProgram := rfl

def main (args : List String) : IO Unit := do
  let [dir,step] := args | throw (IO.userError "expected stream directory and step")
  let some i := step.toNat? | throw (IO.userError "invalid step")
  let some vk := RFBadge.parseHex32 (← IO.FS.readFile (dir ++ "/vk.hex")).trimAscii.toString
    | throw (IO.userError "invalid public key")
  let ids ← IO.FS.readBinFile (dir ++ "/statements")
  unless 0 < i && 32 * i ≤ ids.size do throw (IO.userError "missing statement")
  let c : Digest := Vector.ofFn fun j => ids[32 * (i-1) + j.val]!
  let file ← IO.FS.readBinFile (dir ++ "/proof-" ++ step ++ ".bin")
  let some proof := RFBadge.parseSigned file | throw (IO.userError "invalid signed proof")
  unless Packed674.highGuard proof.π do throw (IO.userError "high-degree guard rejected")
  unless RFBadge.check Challenge.submission vk c file do
    unless SigOkF vk (traceDigestF proof.tr) proof.σ do throw (IO.userError "signature rejected")
    throw (IO.userError "packed verifier rejected")
  IO.println s!"accepted step {i}, {proof.π.size} proof bytes, {proof.tr.length} queries"

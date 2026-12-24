import JointPrivate
import RecursionFast.Badge

open RecursionFast Packed674.JointInner

def main (args : List String) : IO Unit := do
  let [dir,step] := args | throw (IO.userError "expected stream directory and step")
  let some vk := RFBadge.parseHex32 (← IO.FS.readFile (dir ++ "/vk.hex")).trimAscii.toString
    | throw (IO.userError "invalid public key")
  let file ← IO.FS.readBinFile (dir ++ "/proof-" ++ step ++ ".bin")
  let some s := RFBadge.parseSigned file | throw (IO.userError "invalid packet")
  unless s.tr.length == 2112 && SigOkF vk (traceDigestF s.tr) s.σ do
    throw (IO.userError "invalid trace")
  let x := s.tr.take 886
  let y := s.tr.drop 886
  unless (fromTrace x y s.σ).π == s.π do throw (IO.userError "argument reconstruction failed")
  let some recovered := restore vk s.π (s.tr.map Prod.snd) s.σ
    | throw (IO.userError "query reconstruction failed")
  unless recovered.tr == s.tr do throw (IO.userError "reconstructed different queries")
  IO.println s!"reconstructed {s.π.size} proof bytes and {s.tr.length} trace entries"

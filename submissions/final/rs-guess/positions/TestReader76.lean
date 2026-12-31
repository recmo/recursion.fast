import Reader76
import DynamicMatrix76Fixture
import RecursionFast.Badge

open RecursionFast Packed674.Unified Trial Trial.Entry
set_option maxRecDepth 30000

namespace Trial.TestReader

def check (t : DynamicMatrix.Template) (dir : String) : IO Unit := do
  let some vk := RFBadge.parseHex32 (← IO.FS.readFile (dir ++ "/vk.hex"))
    | throw <| IO.userError "bad vk"
  let some c := RFBadge.parseHex32 (← IO.FS.readFile (dir ++ "/statement"))
    | throw <| IO.userError "bad statement"
  let data ← IO.FS.readBinFile (dir ++ "/proof.bin")
  let start ← IO.monoNanosNow
  let some p := RFBadge.parseSigned data | throw <| IO.userError "bad packet"
  unless Lvm.T.accV (Public.branches t) vk c p do
    unless SigOkF vk (traceDigestF p.tr) p.σ do throw <| IO.userError "invalid trace signature"
    throw <| IO.userError "signed verifier rejected proof"
  let stop ← IO.monoNanosNow
  IO.println s!"{dir} accepted {p.π.size} bytes, {p.tr.length} calls in {stop-start} ns"
  unless p.π.size ≥ 59 do throw <| IO.userError "short packet"
  for i in [0,7,3864,p.π.size-59,p.π.size-1] do
    let bad := p.π.set! i (p.π.get! i ^^^ 1)
    if (Public.verify t vk c bad).runSeq p.tr == some true then
      throw <| IO.userError s!"mutation accepted at {i}"
  if (Public.verify t vk c p.π).runSeq p.tr.tail == some true then
    throw <| IO.userError "missing first answer accepted"

def run : IO Unit := do
  let some t := DynamicMatrix.loadTemplate (← IO.FS.readBinFile "matrix76/template.bin")
    | throw <| IO.userError "bad matrix template"
  check t "stream/timed16-public14"
  check t "archive76"

end Trial.TestReader
#eval Trial.TestReader.run

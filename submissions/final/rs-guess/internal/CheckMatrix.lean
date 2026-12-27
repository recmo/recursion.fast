import CheckedMatrix

open Packed674.Columns14.Internal

def main (args : List String) : IO Unit := do
  let emit := fun (msg : String) => do
    IO.println s!"{← IO.monoMsNow} ms {msg}"
    (← IO.getStdout).flush
  emit "initializing checked matrix"
  let d := checkedData
  unless d.1 && d.2.length == 6432 do throw (IO.userError "unexpected correction table")
  emit "testing correction evaluation"
  let p := List.replicate (args.length+41) (1:Lvm.FE2)
  let v := changeEval d.2 1 p
  emit s!"evaluated {d.2.length} terms, zero = {v == 0}"

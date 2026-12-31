import DynamicMatrix76Cache
import DynamicMatrix76Compile
import DynamicMatrix76Fixture
open RecursionFast Packed674.Unified Trial Trial.Entry
set_option maxRecDepth 30000

namespace Trial.TestMatrix

open DynamicMatrix.Symbolic in
private def archive (file : String) : IO Hint := do
  return ⟨← IO.FS.readBinFile ("../recovered/fixture0/" ++ file),
    ← IO.FS.readBinFile ("../recovered/" ++ file ++ ".plan")⟩

open DynamicMatrix.Symbolic in
private def checkArchive (t : DynamicMatrix.Template) : IO Unit := do
  let start ← IO.monoMsNow
  let some s := inputs (← archive "raw.bin") (← archive "release.inv")
      (← archive "reduce0.inv") (← archive "reduce1.inv")
    | throw <| IO.userError "bad matrix hints"
  unless cached t s do throw <| IO.userError "archived sparse plan comparison failed"
  IO.println s!"archived sparse plan accepted in {(← IO.monoMsNow)-start} ms"

private def checkProgram (data : ByteArray) : IO Unit := do
  let start ← IO.monoMsNow
  let some u := DynamicMatrix.Child.Shape.setup data (← archive "release.inv")
      (← archive "reduce0.inv") (← archive "reduce1.inv") true
    | throw <| IO.userError "generated child matrix comparison failed"
  IO.println s!"generated {u.ly.val.blocks.length} blocks accepted in {(← IO.monoMsNow)-start} ms"

def fixture (file : String) : IO (Proof × Trace) := do
  let data ← IO.FS.readBinFile file
  let get := fun i => number (data.extract i (i+8))
  let endAt := 8 + get 0
  let count := get endAt
  unless count ≤ 16384 do throw <| IO.userError "bad count"
  let mut i := endAt + 8
  let mut entries := #[]
  for _ in [:count] do
    let j := i+8+get i
    entries := entries.push (data.extract (i+8) j,readDigestAt data j)
    i := j+32
  unless i+597*8 == data.size do throw <| IO.userError "bad length"
  return (data.extract 8 endAt,entries.toList)

def check (t : DynamicMatrix.Template) (file statements mat : String) : IO Unit := do
  let (pi,log) ← fixture file
  let stmts ← IO.FS.readBinFile statements
  let c := readDigestAt stmts (stmts.size-32)
  let some pub := recoverPrefix true c pi log | throw <| IO.userError "missing prefix"
  let data ← IO.FS.readBinFile mat
  unless data.size == 688 do throw <| IO.userError "bad challenge file"
  let g := Packed674.readE data 0
  let expected := Packed674.readE data 16
  let point := (List.range 41).map fun i => Packed674.readE data (32+16*i)
  let start ← IO.monoNanosNow
  let v := DynamicMatrix.evaluate t pub.left pub.right g point
  unless v == expected do
    throw <| IO.userError s!"{file} actual {v.re.val} {v.im.val}, expected {expected.re.val} {expected.im.val}"
  IO.println s!"{file} matched in {(← IO.monoNanosNow)-start} ns"

def run : IO Unit := do
  let data ← IO.FS.readBinFile "matrix76/template.bin"
  if (← IO.getEnv "RF_GENERATE_MATRIX_PLAN") = some "1" then checkProgram data
  let some t := DynamicMatrix.loadTemplate data
    | throw <| IO.userError "bad matrix fixture"
  if (← IO.getEnv "RF_CHECK_MATRIX_PLAN") = some "1" then checkArchive t
  check t "stream/timed16-public14/proof.bin" "stream/statements" "fixture76/freshmat"
  check t "../recovered/stream/trial14.bin" "../recovered/stream/statements" "fixture76/archivemat"

end Trial.TestMatrix
#eval Trial.TestMatrix.run

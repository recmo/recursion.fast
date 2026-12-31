import Projection76
open RecursionFast Packed674.Unified Trial Trial.Entry
set_option maxRecDepth 30000

namespace Trial.TestCapture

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

-- Count the distinct left operands of the 16-word carry message dots.
open Packed674.Unified.Terminal.Grid Lvm6.V in
def distinct (r : Capture.Result) : Nat :=
  let rows := powerRows (r.core.sp.1.point.take 12).toArray
  let keys := rows.toList.map fun row =>
    let page := row.toList.drop 7
    (List.range 16).map (fun i => eqAtFB page i)
  keys.eraseDups.length

def check : IO Unit := do
  let (pi,t) ← fixture ((← IO.getEnv "PACKET76").getD "stream/timed16-public14/proof.bin")
  let stmts ← IO.FS.readBinFile "stream/statements"
  let c := readDigestAt stmts (stmts.size-32)
  let stem := (← IO.getEnv "CAPTURE76").getD "fixture76/freshparts"
  let vk := readDigestAt (← IO.FS.readBinFile (stem ++ "vk")) 0
  let out ← IO.FS.readBinFile (stem ++ "eq")
  let mat ← IO.FS.readBinFile (stem ++ "mat")
  let rest ← IO.FS.readBinFile (stem ++ "rest")
  unless out.size == 32 && mat.size == 688 && rest.size == 48 do throw <| IO.userError "bad fixture size"
  let projection := Packed674.readE out 0
  let target := Packed674.readE out 16
  let matrix : Capture.Matrix := fun _ _ g pt =>
    if g == Packed674.readE mat 0 && pt == (List.range 41).map (fun i => Packed674.readE mat (32+16*i))
    then Packed674.readE mat 16
    else panic! "matrix challenge mismatch"
  let capture : Opening.Capture := fun k stmt a b f last => do
    let (value,verify) ← Capture.build matrix (fun r eq =>
      dbg_trace s!"{distinct r} distinct carry message weight vectors"
      let a := Capture.typed r eq
      let b := Capture.sponge r eq
      let c := Capture.planes r eq
      let actual := Capture.withLink (fun _ _ => a + b + c) r eq
      if a != Packed674.readE rest 0 then panic! "typed projection mismatch"
      else if b != Packed674.readE rest 16 then panic! "sponge projection mismatch"
      else if c != Packed674.readE rest 32 then panic! "plane projection mismatch"
      else if actual != projection then panic! "link projection mismatch"
      else actual) k stmt a b f last
    if value != target then
      dbg_trace "target mismatch"
      none
    else some (value,verify)
  let program := terminal true (Opening.reader capture) vk c pi
  unless program.runSeq t == some true do throw <| IO.userError "arithmetic or equation mismatch"
  IO.println s!"Matched {t.length} queries, matrix challenge, target, typed, sponge, plane and link projections"

end Trial.TestCapture
#eval Trial.TestCapture.check

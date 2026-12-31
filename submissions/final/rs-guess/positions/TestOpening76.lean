import OpeningLog76
open RecursionFast Packed674.Unified Trial Trial.Entry
set_option maxRecDepth 30000

namespace Trial.TestOpening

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

def check : IO Unit := do
  let (pi,t) ← fixture ((← IO.getEnv "PACKET76").getD "stream/timed16-public14/proof.bin")
  let stmts ← IO.FS.readBinFile "stream/statements"
  let c := readDigestAt stmts (stmts.size-32)
  let out ← IO.FS.readBinFile ((← IO.getEnv "EQUATION76").getD "fixture76/eq")
  unless out.size == 32 do throw <| IO.userError "bad native equation"
  let projection := Packed674.readE out 0
  let target := Packed674.readE out 16
  let capture := fun (y z : Lvm.FE2) => show Opening.Capture from
    fun _ _ _ _ _ _ => some (y,fun e =>
      e.alphas.size == 12 && e.poly.size == 128 && e.required == z)
  let program := fun y z packet => terminal true (Opening.reader (capture y z)) Lvm.zeroDigest c packet
  let run := program target projection
  unless (run pi).runSeq t == some true do throw <| IO.userError "opening mismatch"
  IO.println s!"Matched {t.length} queries and final native projection"
  unless (run pi).runLog t == some true do throw <| IO.userError "log mismatch"
  if (program (target+1) projection pi).runSeq t == some true ||
      (program target (projection+1) pi).runSeq t == some true then
    throw <| IO.userError "accepted altered equation"
  let some (_,_,body) := Opening.recoverBody c pi t | throw <| IO.userError "recovery failed"
  let some o := Transport.decode (pi.extract 0 (pi.size-59)) | throw <| IO.userError "wire"
  let some (q,_) := t.find? (fun (q,d) => q.size == 1648 && Lvm.digestBytes d == o.tag)
    | throw <| IO.userError "missing commitment"
  let start := Transport.tagAt-1024
  unless body.size == o.data.size && body.extract start (start+1616) == q.extract 32 1648 do
    throw <| IO.userError "reconstructed polynomial mismatch"
  if (Opening.recoverBody c pi (t.filter (fun x => x.1 != q))).isSome then
    throw <| IO.userError "recovered without commitment"
  for i in [3960,5224,8712,14312,pi.size-60] do
    if (run (pi.set! i (pi.get! i ^^^ 1))).runSeq t == some true then
      throw <| IO.userError s!"changed byte {i}"
  IO.println "Checked log replay and negative cases"
end Trial.TestOpening
#eval Trial.TestOpening.check

import Dispatch76

open RecursionFast Packed674.Unified Trial Trial.Entry
set_option maxRecDepth 30000

namespace Trial.TestDispatch

def readPacket (file : String) : IO (Proof × Trace) := do
  let data ← IO.FS.readBinFile file
  let get := fun i => number (data.extract i (i+8))
  let endAt := 8 + get 0
  let count := get endAt
  unless count ≤ 16384 do throw <| IO.userError "trace too long"
  let mut i := endAt + 8
  let mut entries := #[]
  for _ in [0:count] do
    let j := i+8+get i
    entries := entries.push (data.extract (i+8) j,readDigestAt data j)
    i := j+32
  unless i+597*8 == data.size do throw <| IO.userError "packet length"
  return (data.extract 8 endAt,entries.toList)

def check : IO Unit := do
  let (child,tr) ← readPacket "stream/child.bin"
  let some h := Packed674.Unified.parse child | throw <| IO.userError "child header"
  let stmts ← IO.FS.readBinFile "stream/statements"
  let c := readDigestAt stmts (stmts.size-32)
  unless c == nodeStmt h.A h.B do throw <| IO.userError "child statements"
  for b in [true,false] do
    let (pi,t) ← readPacket (if b then "stream/trial14.bin" else "stream/trial15.bin")
    -- Check only the prefix through the seed, never accept a terminal proof here.
    let checkPrefix : Reader := fun vk statement body a d state => .ret (
      vk == h.vk && statement == c && body == pi.extract 0 (pi.size-59) &&
      a == ((tr.drop 1151).take 7).toArray.map (fun x => number ⟨x.2.toArray⟩) &&
      d == ((tr.drop 1451).take 4).toArray.map (fun x => number ⟨x.2.toArray⟩) &&
      state == t[10]!.2)
    let ok := fun schedule proof log =>
      (Lvm.T.Vwith (dispatch schedule checkPrefix) h.vk c proof).runSeq log == some true
    unless ok b pi (t.take 11) && !ok (!b) pi (t.take 11) && !ok b pi (t.take 10) &&
        !ok b pi t do throw <| IO.userError "unexpected terminal prefix result"
    for i in [pi.size-59,pi.size-1] do
      if ok b (pi.set! i (pi.get! i ^^^ 1)) (t.take 11) then
        throw <| IO.userError "mutated disclosure"
    IO.println s!"Checked first 11 calls for {if b then 14 else 15} draws"
    (← IO.getStdout).flush
  if (← IO.getEnv "CHECK_PREFIX_ONLY").isSome then return
  let reject : Reader := fun _ _ _ _ _ _ => .ret false
  let v := Lvm.T.Vwith (dispatch true reject) h.vk
  unless tr.length == 1624 do throw <| IO.userError "child length"
  for statement in [h.A,h.B] do
    unless (v statement child).runSeq tr == some true do throw <| IO.userError "child replay"
  unless (v c child).runSeq tr != some true &&
    (v h.A child).runSeq tr.tail != some true do throw <| IO.userError "invalid child"
  IO.println "Checked both child statements, wrong statement and truncated trace"

end Trial.TestDispatch

#eval Trial.TestDispatch.check

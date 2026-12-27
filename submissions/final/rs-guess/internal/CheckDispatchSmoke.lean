import PrivateDispatch
import SharedFixture
-- Use the same verifier wrapper as PrivateEntry.submission. The signed fixture
-- loader checks the trace signature before the dispatch reads its answers.

open RecursionFast Packed674.Columns14
def main (args : List String) : IO Unit := do
  unless args.head? == some "--signed" do
    throw <| IO.userError "expected --signed KEY FILE STATEMENTS [PADDING_OFFSET ...]"
  let (vk, stmt, pi, tr) ← SharedFixture.load (args.take 4)
  (← IO.getStdout).flush
  unless Lvm6.Cert.isB pi && PrivateEntry.layout vk stmt pi do
    throw <| IO.userError "layout rejected"
  let check := Lvm6.VTw.VwithS PrivateEntry.dispatch
  unless (check vk stmt pi).runSeq tr.toList == some true do
    throw <| IO.userError "private dispatch rejected"
  IO.println s!"Accepted {pi.size} bytes and {tr.size} queries through VTw.VwithS PrivateEntry.dispatch"
  (← IO.getStdout).flush
  let answers := tr.toList
  let reject : String → Proof → IO Unit := fun (name : String) (p : Proof) => do
    if (check vk stmt p).runSeq answers == some true then
      throw <| IO.userError s!"accepted {name}"
  let flip := fun (d : Digest) => Lvm.digestAt ((Lvm.digestBytes d).set! 0 (d[0] ^^^ 1)) 0
  if (check vk (flip stmt) pi).runSeq answers == some true then
    throw <| IO.userError "accepted another statement"
  if (check (flip vk) stmt pi).runSeq answers == some true then
    throw <| IO.userError "accepted another key"
  if (check vk stmt pi).runSeq answers.tail == some true then
    throw <| IO.userError "accepted a short trace"
  reject "empty proof" .empty
  reject "truncated proof" (pi.extract 0 (pi.size-1))
  reject "trailing byte" (pi.push 0)
  let base := Internal.packedSize-96
  let offsets := [0,7,8,Internal.dataEnd-96,base-1,base,Internal.omitted-96,pi.size-1]
  for i in offsets do
    reject s!"mutation at {i}" (pi.set! i (pi[i]! ^^^ 128))
  for arg in args.drop 4 do
    let some i := arg.toNat? | throw <| IO.userError s!"invalid padding offset {arg}"
    unless i < pi.size && pi[i]! < 128 do
      throw <| IO.userError s!"expected an unused high bit at {i}"
    reject s!"noncanonical padding at {i}" (pi.set! i (pi[i]! ||| 128))
  IO.println s!"Rejected malformed proofs, wrong statement, wrong key, short trace, {offsets.length} mutations and {(args.drop 4).length} padding edits"

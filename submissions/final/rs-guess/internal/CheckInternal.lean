import PrivateVerifier
import SharedFixture

open RecursionFast Packed674.Columns14

def main (args : List String) : IO Unit := do
  let (vk, stmt, pi, tr) ← SharedFixture.load args
  let check := fun p => (Internal.verify vk stmt p).runSeq tr.toList == some true
  unless check pi do throw (IO.userError "internal accumulator proof rejected")
  IO.println s!"Accepted {pi.size} bytes and {tr.size} queries with internal accumulation"
  for i in [8,104,Internal.dataEnd,Internal.packedSize-1,Internal.omitted,pi.size-1] do
    if check (pi.set! i (pi[i]! ^^^ 128)) then throw (IO.userError s!"accepted mutation at {i}")
  if (Internal.verify vk stmt pi).runSeq tr.toList.tail == some true then
    throw (IO.userError "accepted shortened trace")
  IO.println "Rejected mutations and shortened trace"

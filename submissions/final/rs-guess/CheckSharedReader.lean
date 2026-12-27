import SharedFixture

open RecursionFast Packed674 Packed674.Wire Packed674.Columns14

def main (args : List String) : IO Unit := do
  let (vk, stmt, pi, tr) ← SharedFixture.load args
  let check := fun p => (SharedReader.verify vk stmt p).runSeq tr.toList == some true
  unless check pi do throw (IO.userError "shared reader rejected native proof")
  for i in [8,824,SharedLayout.dataEnd,SharedLayout.packedSize-1,SharedReader.omitted,pi.size-1] do
    if check (pi.set! i (pi[i]! ^^^ 128)) then throw (IO.userError s!"accepted mutation at {i}")
  unless (SharedReader.verify vk stmt pi).runSeq tr.toList.tail != some true do
    throw (IO.userError "accepted shortened trace")
  IO.println s!"Shared reader accepted {pi.size} bytes, {tr.size} queries and rejected mutations"

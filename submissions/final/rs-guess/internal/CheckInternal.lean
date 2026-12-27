import PrivateVerifier
import SharedFixture

open RecursionFast Packed674.Columns14

def main (args : List String) : IO Unit := do
  let (vk, stmt, pi, tr) ← SharedFixture.load args
  let check := fun p => (Internal.verify vk stmt p).runSeq tr.toList == some true
  (← IO.getStdout).flush
  unless check pi do throw (IO.userError "internal accumulator proof rejected")
  IO.println s!"Accepted {pi.size} bytes and {tr.size} queries with internal accumulation"
  (← IO.getStdout).flush
  let flip := fun (d : Digest) => Lvm.digestAt ((Lvm.digestBytes d).set! 0 (d[0] ^^^ 1)) 0
  if (Internal.verify vk (flip stmt) pi).runSeq tr.toList == some true then
    throw (IO.userError "accepted another statement")
  if (Internal.verify (flip vk) stmt pi).runSeq tr.toList == some true then
    throw (IO.userError "accepted another verification key")
  if (Internal.verify vk stmt pi).runSeq tr.toList.tail == some true then
    throw (IO.userError "accepted shortened trace")
  let base := Internal.packedSize-96
  for i in [0,7,8,Internal.dataEnd-96,base-1,base,Internal.omitted-96,pi.size-1] do
    if check (pi.set! i (pi[i]! ^^^ 128)) then throw (IO.userError s!"accepted mutation at {i}")
  IO.println "Rejected mutations, wrong statement, wrong key and shortened trace"

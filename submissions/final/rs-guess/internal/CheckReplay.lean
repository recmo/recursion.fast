import PrivateDispatch
import SharedFixture

open RecursionFast Packed674.Columns14

def main (args : List String) : IO Unit := do
  let (vk, stmt, pi, full) ← SharedFixture.load args
  -- Domain and Merkle queries are interleaved with the Fiat–Shamir chain.
  let tr := full.filter fun e => !([16,69,229,261].contains e.1.size)
  unless tr.size > SharedChain.schedule.length do throw (IO.userError "short replay trace")
  unless PrivateEntry.layout vk stmt pi do throw (IO.userError "private layout mismatch")
  let tape := PrivateEntry.replayPrefix stmt pi
  unless tape.size = 1949*8 do throw (IO.userError "wrong replay window")
  let mut st := Lvm.zeroDigest
  for i in [:SharedChain.schedule.length] do
    let (q,a) := tr[i]!
    let expected := SharedChain.target tape i st
    unless q == expected do
      let pos := (List.range (min q.size expected.size)).find? fun j => q[j]! != expected[j]!
      throw (IO.userError s!"replay mismatch at query {i}, span {SharedChain.span i}, expected {expected.size} got {q.size}, first difference {pos}")
    st := a
  let pos := Packed674.Machine.PolyLog.tokenAt
  let (query,answer) := tr[SharedChain.schedule.length]!
  unless query.size = 1648 && query.extract 0 32 == Lvm.digestBytes st &&
      pi.extract pos (pos+32) == Lvm.digestBytes answer &&
      pi.extract (pos-1024) pos == query.extract 32 1056 &&
      pi.extract (pos+32) (pos+480) == query.extract 1200 1648 do
    throw (IO.userError "tagged terminal polynomial differs from log")
  IO.println s!"Matched {SharedChain.schedule.length} extractor queries from statement and proof"

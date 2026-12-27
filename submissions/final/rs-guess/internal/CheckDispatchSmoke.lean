import PrivateDispatch
import SharedFixture
-- Use the same verifier wrapper as PrivateEntry.submission. The signed fixture
-- loader checks the trace signature before the dispatch reads its answers.

open RecursionFast Packed674.Columns14
def main (args : List String) : IO Unit := do
  unless args.head? == some "--signed" do
    throw <| IO.userError "expected --signed KEY FILE STATEMENTS"
  let (vk, stmt, pi, tr) ← SharedFixture.load args
  (← IO.getStdout).flush
  unless Lvm6.Cert.isB pi && PrivateEntry.layout vk stmt pi do
    throw <| IO.userError "layout rejected"
  let check := Lvm6.VTw.VwithS PrivateEntry.dispatch
  unless (check vk stmt pi).runSeq tr.toList == some true do
    throw <| IO.userError "private dispatch rejected"
  IO.println s!"Accepted {pi.size} bytes and {tr.size} queries through VTw.VwithS PrivateEntry.dispatch"

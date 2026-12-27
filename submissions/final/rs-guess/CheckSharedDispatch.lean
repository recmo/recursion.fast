import SharedAcceptance
import SharedFixture

open RecursionFast Packed674.Columns14

def main (args : List String) : IO Unit := do
  let (vk, stmt, pi, tr) ← SharedFixture.load args
  unless Lvm6.Cert.isB pi && SharedEntry.layout pi do
    throw (IO.userError "terminal layout rejected")
  let check := fun p => (SharedEntry.dispatch vk stmt p).runSeq tr.toList == some true
  unless check pi do throw (IO.userError "terminal dispatch rejected")
  if check (pi.set! 72 (pi[72]! ^^^ 1)) then throw (IO.userError "accepted wrong key")
  if check (pi.extract 0 19637) then throw (IO.userError "accepted short scanner input")
  IO.println s!"Shared dispatch accepted {pi.size} bytes and rejected key and length changes"

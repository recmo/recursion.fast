import SharedAcceptance
import SharedFixture

open RecursionFast Packed674.Columns14

def main (args : List String) : IO Unit := do
  -- Optional physical offsets from audit_paths.py, after the fixture arguments.
  let n := if args.head? == some "--signed" then 4 else 1
  let (vk, stmt, pi, tr) ← SharedFixture.load (args.take n)
  unless Lvm6.Cert.isB pi && SharedEntry.layout pi do
    throw (IO.userError "terminal layout rejected")
  let check := fun p => (SharedEntry.dispatch vk stmt p).runSeq tr.toList == some true
  unless check pi do throw (IO.userError "terminal dispatch rejected")
  if check (pi.extract 0 104 ++ pi.extract 824 pi.size) then
    throw (IO.userError "accepted missing accumulator")
  if check (pi.set! 72 (pi[72]! ^^^ 1)) then throw (IO.userError "accepted wrong key")
  if check (pi.extract 0 19637) then throw (IO.userError "accepted short scanner input")
  if (SharedEntry.dispatch vk stmt pi).runSeq tr.toList.tail == some true then
    throw (IO.userError "accepted incomplete trace")
  for arg in args.drop n do
    let some i := arg.toNat? | throw (IO.userError "invalid padding offset")
    unless i < pi.size && pi[i]! < 128 do throw (IO.userError s!"bad padding offset {i}")
    if check (pi.set! i (pi[i]! ^^^ 128)) then throw (IO.userError s!"accepted padding at {i}")
    IO.println s!"Rejected nonzero padding at byte {i}"
  IO.println s!"Shared dispatch accepted {pi.size} bytes and rejected key and length changes"

import PackedFront
open Packed674

def main (args : List String) : IO Unit := do
  let pi ← IO.FS.readBinFile args.head!
  let raw ← IO.FS.readBinFile (args.head! ++ ".raw")
  unless Front.expand pi == some raw do throw (IO.userError "front decoding differs")
  unless Front.expand (pi.push 42) == some raw do throw (IO.userError "PCS byte consumed")
  for bad in [pi.set! 0 0,pi.set! 7 0,pi.set! 6223 4,pi.extract 0 6223] do
    unless (Front.expand bad).isNone do throw (IO.userError "invalid framing accepted")
  IO.println s!"{pi.size} packed bytes decoded into {raw.size} logical bytes"
  let init : Lvm6.V.NS := ⟨840,⟨Array.replicate 96 0⟩,Lvm.zeroDigest,[],[],[],0⟩
  let run := Lvm6.V.driveN raw [] Front.schedule init fun last =>
    .ret (last.off == raw.size && last.buf.isEmpty)
  let zero := fun _ : ByteArray => Lvm.zeroDigest
  unless run.run zero do throw (IO.userError "front cursor mismatch")
  let qs := run.queries zero
  unless qs.length == Lvm6.V.queriesOf [] Front.schedule && (qs.head?.map ByteArray.size) == some 136 do
    throw (IO.userError "wrong seed absorption or query count")
  IO.println s!"{qs.length} front queries and 96 pending seed bytes matched the schedule"

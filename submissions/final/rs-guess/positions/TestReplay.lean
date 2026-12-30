import Replay
open RecursionFast Lvm6.Inner4Ary Packed674.Unified Trial Trial.Replay
set_option maxRecDepth 20000

def checkPublic (dir : String) (tr : Array (ByteArray × Digest)) : IO Unit := do
  let os := opensOnly4 cfg.shape.levels (items cfg.shape)
  let ans := fun i => number ⟨tr[i]!.2.toArray⟩
  let wire := bytes 59 (pack 20 20 (ans os[0]!.pd0) (ans os[1]!.pd0))
  let H := fun q => Keccak.digestB (bytes 32 (List.range 32 |>.foldl (fun x _ => 256*x+7) 0) ++ q)
  let expand := fun w => (reveal 20 20 7 4 w).run H
  let some (a,b) := expand wire | throw <| IO.userError "bad reveal"
  for (o,ds) in [(os[0]!,a),(os[1]!,b)] do
    for j in [0:ds.size] do
      unless ans (o.pd0+j) == ds[j]! do throw <| IO.userError s!"bad answer {o.pd0+j}"
      if j > 0 then
        unless tr[o.pd0+j]!.1 == bytes 32 ds[j-1]! do throw <| IO.userError "bad continuation"
    let pos := positions o ds
    -- Compare the fast tables with the functions covered by nwF_spec and novN_eq.
    for x in pos do
      let ws := factors x
      let ref := Lvm6.V.nwF (Lvm.Loop.Build.kOf x)
      unless ws.toList == ref.take 16 do throw <| IO.userError "vanishing factors"
      let bits := if o.h == 22 then 3 else 9
      let bs := basis ws bits
      for j in [0:bs.size] do
        unless bs[j]! == Lvm6.V.novN ref j bits do throw <| IO.userError "basis"
    for i in [0:o.t] do
      let start := o.i0+i*(1+o.path4)
      let x := pos[i]!
      for j in [0:o.path4] do
        let child := 32*((x >>> (2*j))%4)
        unless tr[start+j+1]!.1.extract child (child+32) == Lvm.digestBytes tr[start+j]!.2 do
          throw <| IO.userError "bad child"
      let root := x >>> (2*o.path4)
      let off := 32+32*(root%16)
      unless tr[o.ce+root/16]!.1.extract off (off+32) == Lvm.digestBytes tr[start+o.path4]!.2 do
        throw <| IO.userError "bad root"
  unless (expand (wire.extract 0 58)).isNone && (expand (wire.push 0)).isNone do
    throw <| IO.userError "bad size accepted"
  IO.FS.writeBinFile (dir ++ "/reveal") wire
  IO.println "Verified 11 answers, 9 continuations, 51 paths"

def test (base : String) (old : Bool) : IO Unit := do
  let dir := base ++ (if old then "/master" else "/76")
  IO.println s!"Reading {dir}"
  (← IO.getStdout).flush
  let pi ← IO.FS.readBinFile (dir ++ "/joint.bin")
  let file ← IO.FS.readBinFile (dir ++ "/joint.trace")
  let some h := Packed674.Unified.parse pi | throw <| IO.userError "header"
  let mut off := 0
  let mut tr : Array (ByteArray × Digest) := #[]
  for n in (if old then lengths else lengths76) do
    unless number (file.extract off (off+8)) == n do throw <| IO.userError "bad length"
    tr := tr.push (file.extract (off+8) (off+8+n),readDigestAt file (off+8+n))
    off := off+40+n
  unless off == file.size && Link4.reassemble4 (if old then planOnly4 shape.levels headerBytes schedule else Trial.Replay.plan) tr.toList == pi do
    throw <| IO.userError "reassembly"
  IO.println s!"{dir} reassembled"
  if !old then checkPublic dir tr
  (← IO.getStdout).flush
  if (← IO.getEnv "CHECK_PATHS_ONLY").isSome then return
  let v := if old then verifier else verify replay76
  let log := tr.toList
  IO.println s!"Checking static guards"
  (← IO.getStdout).flush
  unless Lvm6.Inner4Ary.Asm.guardInner4All && Lvm6.Inner4Ary.Node.ksRegAffInner4B do throw <| IO.userError "static guards"
  IO.println "Static guards passed"
  (← IO.getStdout).flush
  for c in [h.A,h.B] do
    let start ← IO.monoNanosNow
    unless (v h.vk c pi).runSeq log == some true do throw <| IO.userError s!"rejected {dir}"
    IO.println s!"{dir} replay ns {(← IO.monoNanosNow)-start}"
    (← IO.getStdout).flush
  for i in [8,72,920,952,pi.size-1] do
    let bad := pi.set! i (pi.get! i ^^^ 1)
    if (v h.vk h.A bad).runSeq log == some true then throw <| IO.userError "mutation accepted"
  if (v h.vk h.A pi).runSeq log.tail == some true then throw <| IO.userError "truncated"

def main : IO Unit := do
  let some dir ← IO.getEnv "JOINT_DIR" | throw <| IO.userError "set JOINT_DIR"
  test dir false
  test dir true

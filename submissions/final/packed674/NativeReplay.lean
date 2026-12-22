import PackedVerifier

open RecursionFast Packed674 Lvm6 Lvm6.V

def readDigest (bytes : ByteArray) (i : Nat) : Digest :=
  Vector.ofFn fun j => bytes[i + j.val]!

def consume (trace : List (ByteArray × Digest)) (p : OProg Bool) : IO ByteArray := do
  let mut prog := p
  let mut k := 0
  for (q,d) in trace do
    match prog with
    | .ret _ => throw (IO.userError s!"returned before query {k}")
    | .query wanted next =>
      unless wanted == q do
        throw (IO.userError s!"query {k} mismatch, expected {wanted.size} bytes, got {q.size}")
      prog := next d
    k := k+1
  match prog with
  | .ret _ => throw (IO.userError "the front did not reach the packed opening")
  | .query q _ => return q

def main (args : List String) : IO Unit := do
  let dir := args.head! ++ "/"
  let full := args.contains "--full"
  let base := dir ++ if full then "native" else "prefix"
  let pi ← IO.FS.readBinFile (base ++ ".pi")
  let hdr ← IO.FS.readBinFile (dir ++ "header.bin")
  let state ← IO.FS.readBinFile (dir ++ "prefix.state")
  let bytes ← IO.FS.readBinFile (base ++ ".trace")
  let mut offset := 0
  let mut trace := #[]
  while offset < bytes.size do
    unless offset + 8 ≤ bytes.size do throw (IO.userError "missing trace item")
    let n := Layer.little bytes offset 8
    offset := offset+8
    unless n ≤ queryCap && offset+n+32 ≤ bytes.size do throw (IO.userError "invalid trace item")
    trace := trace.push (bytes.extract offset (offset+n),readDigest bytes (offset+n))
    offset := offset+n+32
  unless offset == bytes.size && (full || (trace.size == 213 && pi.size == 6224+136)) && state.size == 32 do
    throw (IO.userError "incorrect prefix length")
  let vk := readDigest hdr 88
  let stmt := stmtWith leafStmtF nodeStmtF hdr
  if args.contains "--target" then
    let terms ← IO.FS.readBinFile (dir ++ "terms.bin")
    let some front := Front.expand pi | throw (IO.userError "bad compact front")
    let ns : NS := ⟨840, pi.extract 6264 6360, (trace)[31]!.2, [], [], [], 0⟩
    let run := driveN front [] Front.schedule ns fun last =>
      let x := hdrView P17B (Subfield32.Fast.hdrBytesB front)
      match Front.frontClaim x front last.acc.reverse with
      | some ((target,_),[]) => .ret (bytesE target == terms.extract 32 48)
      | _ => .ret false
    unless run.runSeq (trace.toList.drop 32) == some true do
      throw (IO.userError "native target mismatch")
    IO.println "Lean reproduced the native batched target from the recursive transcript"
    return
  if full then
    let ids ← IO.FS.readBinFile (dir ++ "statements")
    let leaf ← IO.FS.readBinFile (dir ++ "leaf")
    unless vk == readDigest ids 0 && stmt == nodeStmtF (readDigest ids 32) (readDigest leaf 0) do
      throw (IO.userError "wrong native statement or verification key")
    let program := if args.contains "--dispatch" then verifier vk stmt pi else Front.verify vk stmt pi
    unless program.runSeq trace.toList == some true do throw (IO.userError "native recursive proof rejected")
    IO.println s!"accepted {pi.size} native proof bytes, {trace.size} transcript queries"
    return
  -- Supply only the next three answers and nonce. The next request binds them
  -- to the post-ring state. Stop before asking the oracle for that challenge.
  let tail := ByteArray.mk (Array.replicate 56 0)
  let q ← consume trace.toList (Front.verify vk stmt (pi ++ tail))
  unless q == state ++ tail do throw (IO.userError "packed batch drew from a different state")
  IO.println "Matched 213 oracle queries through the native recursive front and the next batch request"

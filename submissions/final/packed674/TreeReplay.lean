import PackedFront

open RecursionFast Packed674

def digestAt (b : ByteArray) (k : Nat) : Digest :=
  Vector.ofFn fun i => b[k+i.val]!

def prefixOK : List (ByteArray × Digest) → OProg Bool → Bool
  | [], .query _ _ => true
  | (q,d)::xs, .query q' next => q == q' && prefixOK xs (next d)
  | _, _ => false

def main (args : List String) : IO Unit := do
  let b ← IO.FS.readBinFile args.head!
  let n := Layer.little b 0 8
  let pi := b.extract 8 (8+n)
  let mut k := 16+n
  let mut tr := #[]
  for _ in [:Layer.little b (8+n) 8] do
    let len := Layer.little b k 8
    k := k+8
    tr := tr.push (b.extract k (k+len), digestAt b (k+len))
    k := k+len+32
  unless k+4776 == b.size do throw (IO.userError "invalid trace length")
  -- Only the fixture claim is external to the PCS body. The recursive
  -- verifier must derive this value from the front instead.
  let some (q,_) := tr[1]? | throw (IO.userError "missing header")
  let trace := tr.toList
  let data ← IO.FS.readBinFile args[1]!
  unless data.size == 32 do throw (IO.userError "bad differential data")
  let expected := data.extract 0 16
  let target := readE data 16
  let mut hdr := "packed674/opening/v1".toUTF8 ++ bytesE target
  if let some path ← IO.getEnv "P674_STACK" then
    hdr ← IO.FS.readBinFile ((System.FilePath.mk path).withFileName "header.bin")
    let vk := digestAt hdr 88
    let stmt := Lvm6.V.stmtWith leafStmtF nodeStmtF hdr
    unless hdr.size == 840 && Lvm6.V.hdrOkWithM Lvm6.Cert.magicB leafStmtF
        nodeStmtF 131072 vk stmt hdr do throw (IO.userError "bad B header")
    -- Only the header and PCS seed are real here. Stop at the first sponge
    -- query, before the zero-filled slots would be interpreted as a proof.
    let dummy := ByteArray.mk #[83,0,0,0,0,0,0,3] ++ hdr.extract 24 840 ++
      ByteArray.mk (Array.replicate 5400 0) ++ pi
    unless trace.length ≥ 32 && prefixOK (trace.take 32) (Front.verify vk stmt dummy) do
      throw (IO.userError "B verifier seed mismatch")
    if prefixOK (trace.take 32) (Front.verify vk stmt (dummy.set! 6224 (dummy[6224]! ^^^ 1))) then
      throw (IO.userError "incorrect commitment accepted in seed prefix")
    IO.println "B header and 32 seed-prefix queries matched, mutated root rejected"
  unless q.size == 32 + hdr.size do throw (IO.userError "invalid header")
  let test := fun body => ((Wire.replay body hdr target).runSeq trace).join
  let rejected := fun body => (test body).isNone
  let some (sizes,eq) := test pi | throw (IO.userError "transcript replay failed")
  unless bytesE eq.required == expected do throw (IO.userError "wrong folded linear functional")
  if args[2]? == some "1" then
    let pt := List.ofFn fun i : Fin 21 =>
      Lvm.FE2.mk ⟨(17+i.val).toUInt64⟩ ⟨(41+3*i.val).toUInt64⟩
    let cl := Lvm6.V.pcF (pt,target)
    unless checkEquation cl eq do throw (IO.userError "point projection mismatch")
    let wrong := Lvm6.V.pcF (pt.reverse,target)
    if checkEquation wrong eq then throw (IO.userError "accepted wrong point")
    IO.println "checked the projected functional using #674 pcF and rejected a reversed point"
  IO.println s!"{tr.size} queries, {pi.size} bytes, row bytes {sizes}"
  for i in [0,32,144,pi.size/2,pi.size-1] do
    unless rejected (pi.set! i (pi[i]! ^^^ 1)) do throw (IO.userError "accepted mutation")
  unless rejected (pi.extract 0 (pi.size-1)) && rejected (pi.push 0) do
    throw (IO.userError "accepted wrong length")
  unless ((Wire.replay pi hdr target).runSeq (trace.dropLast)).isNone do
    throw (IO.userError "accepted short trace")
  IO.println "rejected five mutations, two length errors and a truncated trace"

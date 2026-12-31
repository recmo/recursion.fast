import Transport76
open RecursionFast Packed674.Unified Trial Trial.Entry
set_option maxRecDepth 30000

namespace Trial.TestFront

def fixture (file : String) : IO (Proof × Trace) := do
  let data ← IO.FS.readBinFile file
  let get := fun i => number (data.extract i (i+8))
  let endAt := 8 + get 0
  let count := get endAt
  unless count ≤ 16384 do throw <| IO.userError "bad count"
  let mut i := endAt + 8
  let mut entries := #[]
  for _ in [:count] do
    let j := i+8+get i
    entries := entries.push (data.extract (i+8) j,readDigestAt data j)
    i := j+32
  unless i+597*8 == data.size do throw <| IO.userError "bad length"
  return (data.extract 8 endAt,entries.toList)

def check : IO Unit := do
  let (pi,t) ← fixture ((← IO.getEnv "PACKET76").getD "stream/timed16-public14/proof.bin")
  let stmts ← IO.FS.readBinFile "stream/statements"
  let c := readDigestAt stmts (stmts.size-32)
  let a := t.toArray
  let val := fun (i : Nat) => (Lvm.digestBytes a[i]!.2).extract 0 16
  let compare := fun (s : Initial.Data) (r : Front.Point) =>
    s.state == a[45]!.2 && r.state == a[79]!.2 &&
    s.samples.size == 7 && r.values.size == 34 &&
    Lvm.digestBytes s.cap == a[11]!.1.extract 32 64 &&
    s.pending == a[46]!.1.extract 32 144 &&
    (List.range 7).all (fun i =>
      let sample := s.samples[i]!
      Packed674.bytesE sample.z == val (11+5*i) &&
      sample.weights.length == 4 &&
      (List.range 4).all (fun j => Packed674.bytesE sample.weights[j]! == val (12+5*i+j)) &&
      Packed674.bytesE sample.target == s.pending.extract (16*i) (16*i+16)) &&
    (List.range 34).all (fun i => Packed674.bytesE r.values[i]! == val (46+i))
  -- The fixture ends at the boundary before the first sumcheck polynomial.
  let k : Front.Tail := fun _ _ _ _ _ s r => .ret (compare s r)
  let go := fun wire tr =>
    (terminal true (Front.reader k) Lvm.zeroDigest c wire).runSeq tr == some true
  let short := t.take 80
  unless go pi short && !go pi (t.take 79) && !go pi (t.take 81) do
    throw <| IO.userError "prefix mismatch"
  let some (_,s,r) := Front.recover c pi short | throw <| IO.userError "log recovery failed"
  unless compare s r && (Front.recover c pi (t.take 79)).isNone do
    throw <| IO.userError "inconsistent log recovery"
  for i in [1,3688,3768,3808,3919,5224,pi.size-59,pi.size-1] do
    if go (pi.set! i (pi.get! i ^^^ 1)) short then
      throw <| IO.userError s!"accepted changed byte {i}"
  for i in [11,12,45,46,73,79] do
    let q := a[i]!.1
    let bad := q.set! 0 (q.get! 0 ^^^ 1)
    if go pi (short.set i (bad,a[i]!.2)) then throw <| IO.userError "wrong query"
  -- A second answer cannot supersede the first in the extraction log.
  unless (Front.recover c pi ((a[11]!.1,a[12]!.2)::short)).isNone do
    throw <| IO.userError "inconsistent duplicate"
  IO.println "Checked 80 calls, 7 samples, 34 front challenges, recovery and mutations"
  let ref ← match ← IO.getEnv "TRANSPORT76" with
    | some path => do pure (some (← IO.FS.readBinFile path))
    | none => pure none
  let tail := fun (o : Transport.Opening) => show Transcript.Tail from fun _ _ _ _ _ s f last => .ret (
    ref.all (fun expected =>
      (o.tag ++ f.extract 120 f.size ++ o.data.extract 3864 o.data.size) == expected) &&
    number (o.data.extract 3896 3904) == Initial.nonce (pi.extract 0 (pi.size-59)) &&
    s.state == a[45]!.2 && last.st == a[165]!.2 && last.off == f.size &&
    f.size == 4552 && last.buf.isEmpty)
  let replay := fun wire =>
    terminal true (Transport.reader tail) Lvm.zeroDigest c wire
  let through := t.take 166
  unless (replay pi).runSeq through == some true &&
      (replay pi).runLog through == some true &&
      (replay pi).runSeq (t.take 165) != some true &&
      (replay pi).runSeq (t.take 167) != some true do
    throw <| IO.userError "sumcheck transcript mismatch"
  for i in [8,128,3687,3688,3767] do
    let mask : UInt8 := if i == 3767 then 0x80 else 1
    if (replay (pi.set! i (pi.get! i ^^^ mask))).runSeq through == some true then
      throw <| IO.userError s!"accepted changed front byte {i}"
  let w := pi.extract 0 (pi.size-59)
  if w[3767]! >>> 6 == 2 then
    let alt := w.set! 3767 (w[3767]! ^^^ 0x40)
    let some x := Transport.restore w | throw <| IO.userError "mode 2"
    let some y := Transport.restore alt | throw <| IO.userError "mode 3"
    unless Transcript.front Lvm.zeroDigest c w == Transcript.front Lvm.zeroDigest c alt &&
        y.size == x.size+16 do throw <| IO.userError "mode distinction"
  let base := ((Transport.zeros 20000).set! 0 0x53).set! 7 3
  let mode := fun tag => base.set! 3767 tag
  unless (Transport.decode base).isSome && (Transport.decode (mode 64)).isSome &&
      (Transport.decode (mode 128)).isNone && (Transport.decode (mode 192)).isNone &&
      (Transport.decode ((mode 128).set! 4872 1)).isSome &&
      (Transport.decode ((mode 192).set! 3689 2)).isSome do
    throw <| IO.userError "packing preference"
  IO.println "Checked shared transcript through call 166 in both log and sequence modes"

end Trial.TestFront
#eval Trial.TestFront.check

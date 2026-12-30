import Std

/- Standalone verifier adapter for the experimental tag 11.
   It returns the original, untagged proof for the certified reader. -/
namespace SparseTrial

def widths : Array Nat := #[
  11,6,6,6,6,6,6,6,
  7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,
  8,8,8,8,8,8,8,8,8,8,7,6,6,
  7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,
  8,
  7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,
  8,9,7,7,7,7,7,7,20]

def loc (b : Nat) : Nat := if b < 48 then 1 + b/8 else 3682 + b/8

@[inline] def bit (p : ByteArray) (b : Nat) : UInt8 :=
  (p[loc b]! >>> (b%8).toUInt8) &&& 1

def index (p : ByteArray) (atBit : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [:7] do
    v := v + ((bit p (atBit+i)).toNat <<< i)
  return v

@[noinline] def restore (p : ByteArray) : Option ByteArray := do
  guard (19638 ≤ p.size && p.size ≤ 1048530 && p[0]! == 83 && p[7]! == 3 && p[3767]! ≥ 192)
  let ids := #[index p 425, index p 432, index p 439]
  let mut prev := 7
  for i in ids do
    guard ((i > prev && i < 93) || i == 127)
    prev := i
  guard (ids[0]! != 127)
  let mut out := p.extract 0 3768
  let mut src := 0
  let mut dst := 0
  let mut cur : UInt8 := 0
  for i in [:widths.size] do
    let w := widths[i]!
    let k := if 8 ≤ i && i < 93 then w-3 else w
    for j in [:w] do
      let x := if j < k then bit p (src+j) else if j == k && ids.contains i then 1 else 0
      cur := cur ||| (x <<< (dst%8).toUInt8)
      if dst%8 == 7 then
        out := out.set! (loc dst) cur
        cur := 0
      dst := dst + 1
    src := src + k
  guard (src == 425 && dst == 680)
  out := out.set! 3767 0
  out := out ++ p.extract 3768 4824 ++ ByteArray.mk (Array.replicate 16 0)
  out := out ++ p.extract 4840 p.size ++ p.extract 4824 4840
  for j in [:30] do
    let i := 3737+j
    out := out.push ((p[i]! >>> 6) ||| (p[i+1]! <<< 2))
  return out

end SparseTrial

def main (files : List String) : IO Unit := do
  let mut proofs := #[]
  for file in files do
    let p ← IO.FS.readBinFile file
    let expected ← IO.FS.readBinFile (file ++ ".expected")
    unless SparseTrial.restore p == some expected do throw (IO.userError file)
    proofs := proofs.push p
  let start ← IO.monoNanosNow
  let mut total := 0
  for _ in [:1000] do
    for p in proofs do
      let some q := SparseTrial.restore p | throw (IO.userError "bad encoding")
      total := total + q.size
  let elapsed ← IO.monoNanosNow
  IO.println s!"{proofs.size} round trips, {total} bytes, {(elapsed-start)/(1000*proofs.size)} ns/check"

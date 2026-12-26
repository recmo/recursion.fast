import LeafQuery
open RecursionFast

private def digest (b : ByteArray) (i : Nat) : Digest :=
  Vector.ofFn fun j => b[i+j.val]!

private def u32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + 256*b[i+1]!.toNat + 65536*b[i+2]!.toNat + 16777216*b[i+3]!.toNat

def main (args : List String) : IO Unit := do
  let [width, file] := args | throw (IO.userError "expected live width and fixture")
  let some n := width.toNat? | throw (IO.userError "bad width")
  unless n == 176 || n == 192 do throw (IO.userError "unsupported width")
  let b ← IO.FS.readBinFile file
  unless b.size ≥ 104 do throw (IO.userError "short fixture")
  let root := digest b 0
  let len := u32 b 100
  unless len ≥ 17*256 && 104+len ≤ b.size do throw (IO.userError "short opening")
  let buf := b.extract 104 (104+len)
  let mut tr : Array (ByteArray × Digest) := #[]
  let mut cursor := 104+len
  while cursor < b.size do
    let size := b[cursor]!.toNat
    let stop := cursor+1+size
    unless size == (if tr.size < 17 then n+5 else 69) && stop+32 ≤ b.size do
      throw (IO.userError "bad query")
    tr := tr.push (b.extract (cursor+1) stop, digest b stop)
    cursor := stop+32
  let rows := (List.range 17).map fun i =>
    (u32 b (32+4*i), buf.extract (256*i) (256*(i+1)))
  let run := fun rs => (Packed674.Layer.first.check root rs buf (17*256)).runSeq tr.toList
  unless run rows == some len do throw (IO.userError "replay failed")
  for off in [0,n-1,n,255] do
    let changed := rows.modify 0 fun (p,r) => (p,r.set! off (r[off]! ^^^ 1))
    unless run changed == none do throw (IO.userError "changed row accepted")
  IO.println s!"L0-{n} accepted {len} bytes, {tr.size} queries. Rejected four mutated rows."

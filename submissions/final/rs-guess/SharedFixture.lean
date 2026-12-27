import SharedPrefix
import RecursionFast.Badge

open RecursionFast Packed674 Packed674.Wire Packed674.Columns14
namespace SharedFixture

private def parseTrace (raw : ByteArray) : IO (Array (ByteArray × Digest)) := do
  let mut tr := #[]
  let mut i := 0
  while i < raw.size do
    unless i+40 ≤ raw.size do throw (IO.userError "short query header")
    let n := Layer.little raw i 8
    let j := i+8+n
    unless j+32 ≤ raw.size do throw (IO.userError "short answer")
    tr := tr.push (raw.extract (i+8) j, Vector.ofFn fun k : Fin 32 => raw[j+k.val]!)
    i := j+32
  return tr


def load (args : List String) : IO (Digest × Digest × Proof × Array (ByteArray × Digest)) := do
  if let ["--signed", key, file, statements] := args then
    let some vk := RFBadge.parseHex32 (← IO.FS.readFile key) | throw (IO.userError "invalid key")
    let some proof := RFBadge.parseSigned (← IO.FS.readBinFile file)
      | throw (IO.userError "invalid signed file")
    unless SigOkF vk (traceDigestF proof.tr) proof.σ do
      throw (IO.userError "trace signature rejected")
    let data ← IO.FS.readBinFile statements
    unless data.size ≥ 32 && data.size % 32 == 0 do throw (IO.userError "bad statements")
    IO.println s!"Verified signature on {proof.tr.length} queries"
    return (vk, Lvm.digestAt data (data.size - 32), proof.π, proof.tr.toArray)
  unless args.length == 1 do throw (IO.userError "expected directory or --signed KEY FILE STATEMENTS")
  let dir : System.FilePath := args.headD "."
  let pi ← IO.FS.readBinFile (dir / "terminal.bin")
  let vk := Lvm.digestAt (← IO.FS.readBinFile (dir / "vk.bin")) 0
  let stmt := Lvm.digestAt (← IO.FS.readBinFile (dir / "statement.bin")) 0
  let tr ← parseTrace (← IO.FS.readBinFile (dir / "terminal.trace"))
  return (vk, stmt, pi, tr)

end SharedFixture

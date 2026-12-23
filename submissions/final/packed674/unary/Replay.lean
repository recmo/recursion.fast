import Unary
import RecursionFast.Badge

open RecursionFast Packed674.Unary

/-- Compare the private witness and regenerated queries with a signed merge. -/
def main (args : List String) : IO Unit := do
  let [dir,step,out] := args | throw (IO.userError "expected stream directory, step and witness path")
  let some i := step.toNat? | throw (IO.userError "invalid step")
  let some vk := RFBadge.parseHex32 (← IO.FS.readFile (dir ++ "/vk.hex")).trimAscii.toString
    | throw (IO.userError "invalid public key")
  let ids ← IO.FS.readBinFile (dir ++ "/statements")
  unless 3 ≤ i && 32 * i ≤ ids.size do throw (IO.userError "expected recursive merge")
  let statement := fun (n : Nat) => (Vector.ofFn fun j : Fin 32 => ids[32 * (n-1) + j.val]! : Digest)
  let c := statement i
  let file ← IO.FS.readBinFile (dir ++ "/proof-" ++ step ++ ".bin")
  let some p := RFBadge.parseSigned file | throw (IO.userError "invalid signed proof")
  unless SigOkF vk (traceDigestF p.tr) p.σ do throw (IO.userError "signature rejected")
  let words := encode p.π (p.tr.map Prod.snd)
  let some (π, tr) := unpack vk c words | throw (IO.userError "invalid private stream")
  unless π == p.π && words.length == 15519 do throw (IO.userError "proof roundtrip failed")
  unless tr == p.tr do throw (IO.userError "trace roundtrip failed")
  unless recover tr == π do throw (IO.userError "reassembly failed")
  -- Check the header here. The paired compiled badge runs the full inner
  -- verifier on this same proof without interpreting the static circuit guards.
  unless Lvm6.Inner4Ary.hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 840) &&
      Lvm.u64At π 8 == 2 && π.size == 95800 do throw (IO.userError "wrong merge")
  unless (authenticate tr).runSeq p.tr == some true do throw (IO.userError "query replay failed")
  unless (authenticate tr).runLog p.tr == some true do throw (IO.userError "trace inconsistent")
  let first := p.tr.head!.1
  let missing := p.tr.filter fun e => e.1 != first
  unless (authenticate tr).runLog missing == none do
    throw (IO.userError "replay succeeded without first query")
  if (decode (words ++ [0])).isSome || (decode words.tail).isSome then
    throw (IO.userError "accepted malformed private stream")
  if Lvm6.Inner4Ary.hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk (statement (i-1)) (π.extract 0 840) then throw (IO.userError "accepted wrong statement")
  if accepts vk c π p.tr.tail then throw (IO.userError "accepted truncated trace")
  let (q,a) := p.tr.head!
  let wrong := a.set 0 (a[0] ^^^ 1)
  if (authenticate p.tr).runSeq ((q,wrong) :: p.tr.tail) == some true then
    throw (IO.userError "accepted wrong oracle answer")
  IO.FS.writeBinFile out ⟨(wordsBytes words).toArray⟩
  IO.println s!"step {i}: {words.length} words, reconstructed {π.size} bytes from {tr.length} queries, rejected mutations"

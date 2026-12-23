import UnifiedFast
import UnifiedEmit

open RecursionFast Packed674.Unified

/-- Exercise the complete opening schedule with synthetic zero answers.
    This checks framing and query order only. The real decision must reject. -/
def main : IO Unit := do
  let z := Lvm.zeroDigest
  let zeroes := fun n => ByteArray.mk (Array.replicate n (0 : UInt8))
  let a := nodeStmt z z
  let b := leafStmt z (2^17)
  let pi := "SUniWH02".toUTF8 ++ Lvm.digestBytes a ++ Lvm.digestBytes b ++ Lvm.digestBytes z ++
    zeroes 816 ++ parameterBytes ++ zeroes (166408-952)
  let walk := verify (replay fun _ _ => true)
  let qs := (walk z a pi).queries (fun _ => z)
  let tr := qs.map fun q => (q,z)
  let n := (RecursionFast.traceBytes tr).length
  IO.println s!"proof={pi.size} queries={qs.length} trace={n}"
  unless qs.map ByteArray.size == lengths && qs.length == 1585 && n == 278999 && qs.all (fun q => q.size ≤ queryCap) do
    throw <| IO.userError "unexpected trace layout"
  unless Lvm6.Inner4Ary.Link4.reassemble4 Emit.plan tr == pi do
    throw <| IO.userError "the trace did not reconstruct the proof"
  for c in [a,b] do
    unless (walk z c pi).runSeq tr == some true && (verifier z c pi).runSeq tr == some false do
      throw <| IO.userError "incorrect framing or arithmetic decision"
    unless (walk z c pi).runSeq tr.reverse == none do
      throw <| IO.userError "accepted reordered trace"
  for p in [walk a a pi, walk z z pi, walk z a (pi.extract 0 (pi.size-1)),
      walk z a (pi.set! 920 0), walk z a (pi.set! 7 0)] do
    unless p.runSeq [] == some false do throw <| IO.userError "invalid header"

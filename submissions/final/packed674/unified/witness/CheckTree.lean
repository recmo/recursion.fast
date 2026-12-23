import RecursionFast.Badge
import UnifiedFast

open RecursionFast Packed674.Unified Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Whir4Ext (fTree4Leaf fSponge4Pure ofVF)
open Lvm6.V

-- A reduction fixture starts immediately after a bound header. The
-- integrated prover enters the same reduction after its two OOD claims.
def phase (tree : Bool) (h : Packed674.Unified.Header) : OProg Bool :=
  let items := if tree then shape.treePart else spongePartD8 12
  let core := if tree then fTree4Leaf (treeHeader h) else fSponge4Pure true
  let n := if tree then 12 else 32
  .query ⟨q0Inner4.toArray⟩ fun a =>
    .query (Lvm.digestBytes a ++ transcriptHeader h) fun st =>
      walk4 h.wire shape.levels items ⟨headerBytes, ByteArray.empty, st, [], [], []⟩
        fun ns => .ret (decide (ns.off = h.wire.size) &&
          runVF4 (ofVF (VF.bind core fun result =>
            VF.pure (decide (result.1.pt.length = 21 ∧ result.1.s.length = 64 ∧ result.2.length = n))))
            h.wire ns.acc)

def fixtureTrace (bytes : ByteArray) : Option Trace := Id.run do
  let mut off := 0
  let mut tr := #[]
  for _ in [:bytes.size / 40] do
    if off = bytes.size then break
    if off + 40 > bytes.size then return none
    let size := RFBadge.u64At bytes off
    off := off + 8
    if size > queryCap ∨ off + size + 32 > bytes.size then return none
    let query := bytes.extract off (off + size)
    off := off + size
    tr := tr.push (query, RFBadge.digestAt bytes off)
    off := off + 32
  if off != bytes.size then return none
  return some tr.toList

def main (args : List String) : IO Unit := do
  let dir :: flags := args | throw <| IO.userError "expected fixture directory"
  let tree := flags.isEmpty
  let name := if tree then "tree" else "sponge"
  let π ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".bin")
  let some h := Packed674.Unified.parse π | throw <| IO.userError "bad header"
  let some tr := fixtureTrace (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".trace"))
    | throw <| IO.userError "bad trace"
  unless (phase tree h).runSeq tr == some true do throw <| IO.userError s!"{name} reduction failed"
  let last := π.size-1
  let bad := { h with wire := π.set! last (π.get! last ^^^ 1) }
  unless (phase tree bad).runSeq tr == some false do throw <| IO.userError "changed endpoint accepted"
  IO.println s!"{name} reduction accepted, altered endpoint rejected, {π.size-headerBytes} bytes, {tr.length-2} queries"

import RecursionFast.Badge
import Lvm6Inner4Whir4Ext
import Lvm6VTwBSp

open RecursionFast Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases Lvm6.V
open Lvm6.Inner4Ary.Whir4Ext (ofVF)

private def schedule : List Item4 := (spongePartB P17B).map fun
  | .G g => .G g
  | .D n => .D n
  | .E n => .E n
  | _ => panic! "unexpected opening in the sponge phase"

private def same (bytes : ByteArray) (i : Nat) (c : KClaimF) : Bool := Id.run do
  if c.point.length != 15 || c.weights.size != 1600 || !c.mu.isEmpty then return false
  let mut off := i * 1616 * 16
  for x in #[c.value] ++ c.point.toArray ++ c.weights do
    if x.re.val.toNat != RFBadge.u64At bytes off ||
        x.im.val.toNat != RFBadge.u64At bytes (off + 8) then return false
    off := off + 16
  return true

private def phase (claims π : ByteArray) (seed : Digest) : OProg Bool :=
  walk4 π [] schedule ⟨0, ByteArray.empty, seed, [], [], []⟩ fun ns =>
    .ret (decide (ns.off = π.size) && runVF4 (ofVF (VF.bind fSpongeBodyB fun cs =>
      VF.pure (same claims 0 cs.1 && same claims 1 cs.2))) π ns.acc)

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
  let [dir] := args | throw <| IO.userError "expected fixture directory"
  let claims ← IO.FS.readBinFile (dir ++ "/gkr.claims")
  unless claims.size = 2 * 1616 * 16 do throw <| IO.userError "bad claim length"
  let π ← IO.FS.readBinFile (dir ++ "/gkr.bin")
  let some (_ :: (_, seed) :: tr) := fixtureTrace (← IO.FS.readBinFile (dir ++ "/gkr.trace"))
    | throw <| IO.userError "bad trace"
  unless (phase claims π seed).runSeq tr == some true do throw <| IO.userError "sponge rejected"
  let bad := π.set! 8 (π.get! 8 ^^^ 1)
  if (phase claims bad seed).runSeq tr == some true then throw <| IO.userError "changed body accepted"
  IO.println s!"Terminal GKR accepted {π.size} bytes and {tr.length} queries."

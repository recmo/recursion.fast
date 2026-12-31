import OpeningTrace76GridData
import FrontBatch76Available

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674 Packed674.Wire BEEP
open FirstBatch
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000

abbrev GridHeader := Digest × Array Nat × Array Nat

def HeaderAt (pre hist : Log) (v : GridHeader) : Prop :=
  ∃ (wire : ByteArray) (d e : Digest),
    Slot hist 1 (digestBytes d ++ Entry.boundSeed true v.1 wire v.2.1 v.2.2) e ∧
    WireReady pre wire v.2.1 v.2.2

variable {L t pre tail : Log} {stmt : Digest} {pi : Proof} {p : PrefixData}
    {s : Initial.Data} {q : ByteArray} {j : Fin L.length}

theorem HeaderAt.unique {x y : GridHeader} (a : HeaderAt pre t x) (b : HeaderAt pre t y) : x = y := by
  obtain ⟨_,_,_,aa,ra⟩ := a
  obtain ⟨_,_,_,bb,rb⟩ := b
  obtain ⟨ec,rfl⟩ := same_wire aa bb
  obtain ⟨ea,eb⟩ := same_arrays ra rb
  exact Prod.ext ec (Prod.ext ea eb)

theorem gridHeader_at (clean : ¬FullBad L) (hp : Initial.recover stmt pi L = some (p,s))
    (prior : Grid.Prior76 L s.state t) (more : Log) (log : L = pre ++ tail)
    (hist : History pre q (more.reverse ++ t)) :
    HeaderAt pre (more.reverse ++ t) (stmt,p.left,p.right) := by
  obtain ⟨u,d,len,start,slot⟩ := recover_anchor hp
  obtain ⟨seg,eq,_,fin,out,_⟩ := recovered_seed hp
  obtain ⟨i,key,_,window⟩ := Auth.initial_entry hp
  rw [key,← eq] at window
  have h : History L seg.query u := by
    have cap := window.1
    rw [eq,Initial.question,ByteArray.append_assoc] at cap ⊢
    exact start.atQuery cap
  have bound : (digestBytes s.state ++ ByteArray.empty).size ≤ queryCap := by
    rw [ByteArray.append_empty,show (digestBytes s.state).size = 32 from s.state.size_toArray]; decide
  have ht := (prior .empty bound).unique clean ((h.finish fin).atQuery bound) rfl
  subst t
  let seed := trail seg.query u seg.draw
  have n : seed.length = 37 := by unfold seed; rw [trail_length,len]
  have add : Adds seed (more.reverse ++ seed) more.length := by
    constructor
    · rw [List.length_append,List.length_reverse,Nat.add_comm]
    · rw [List.reverse_append]; exact List.prefix_append _ _
  have pos := slot.next (trail_adds.trans add)
  exact ⟨wireOf pi,d,p.state,pos,ready clean log (recovered_prefix hp) (hist.sub _ pos.mem)⟩

end
end Trial.Entry.Opening.Trace.Route

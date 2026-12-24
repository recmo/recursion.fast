import TerminalEvents

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.Typed
open Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Asm Placement
open Lvm6.V Lvm6.Subfield32.Fast Lvm6.Subfield32.Snd Packed674.Machine
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 30000

attribute [local irreducible] Emit.packet Emit.plan Emit.openings shape schedule decision
  reassemble4 walk4 replay parse validHeader circuit program beforeOpening

theorem cells_one {ly : Lay} (ok : aliases ly = true) (q : Stack) (pub : Nat → K) :
    words q pub ly.one = 1 := by
  have a : Placement.aligned ly = true := (Bool.and_eq_true_iff.mp ok).2
  have h : ly.one = oneY := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).2
  rw [h]
  rfl

theorem packet_replay {M : Mem} {q : Stack} {pub : Nat → K}
    (c : Cells M q pub) (f : HeaderFacts M sigI4) (tr : TraceFacts (wsOf M))
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (arith : Arithmetic M (localHeader M (Emit.packet q).π)) :
    (replay decision (localHeader M (Emit.packet q).π)).runSeq (Emit.packet q).tr = some true := by
  have wire : (localHeader M (Emit.packet q).π).wire = reassemble4 plan (decode6 plan (wsOf M)) := by
    rw [c.trace_eq]
    unfold localHeader Emit.packet
    rfl
  rw [← c.trace_eq]
  obtain ⟨first,drop,sch⟩ := schedule_alignment
  exact replay_start Emit.geometry.2.2.1 tr.chain first drop sch (packet_parse c f).2 wire
    (walk_of_arithmetic gs ks tr wire arith)

def memory (ly : Lay) (q : Stack) (x : Lvm6.Hdr) := memOf ly (words q (publicWords x))

/-- The arithmetic implication is the only semantic premise left over the
    typed program. Both acceptance checks use this exact signed packet. -/
theorem checked {a : Packet} {π : Proof} {vk c : Digest} {L : Log} {ly : Lay} {q : Stack}
    (accepted : Packed674.Front.Accepted L vk c π) (valid : a.Valid L π)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (base : guard ly = true) (aliasesOK : aliases ly = true) (s : Sponge q)
    (good : Lvm6.Ty.WiringRelE program ly (words q (publicWords (hdrView P17B (hdrBytesB a.front)))))
    (arith : let M := memory ly q (hdrView P17B (hdrBytesB a.front))
             Satisfied ly (words q (publicWords (hdrView P17B (hdrBytesB a.front)))) →
             HeaderFacts M sigI4 → TraceFacts (wsOf M) → Arithmetic M (localHeader M (Emit.packet q).π)) :
    ∃ h, Emit.Checked vk c q h := by
  let x := hdrView P17B (hdrBytesB a.front)
  have cells := aliases_sound aliasesOK q (publicWords x)
  have sat := guard_sound base (cells_one aliasesOK q _) good
  obtain ⟨tr,f,sig⟩ := sat.authenticate s cells cells.flag
  obtain ⟨key,stmt⟩ := bind_final accepted valid (packet_links cells f)
  have run := packet_replay cells f tr gs ks (arith sat f tr)
  have eq : digAt (memory ly q x).k sigI4.vk = vk := f.key.symm.trans key
  exact ⟨_,Emit.checked_of_replay key stmt (packet_parse cells f).1
    (by rw [← eq]; exact sig) run⟩

end Packed674.Unified.Terminal

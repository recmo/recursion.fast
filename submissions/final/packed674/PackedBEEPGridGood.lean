import PackedBEEPGridFinish
import PackedNodeRelation

namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.CompactB
open LeanVM.Protocol.Whir Lvm6.Whir
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open BEEP.Grid Future
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {L : Log} {π : Proof} {a : Packet} {u : Assignment keys}
    {vk c : Digest} {extra : Extras}

theorem Valid.static (h : a.Valid L π) (flag : V.flagB = true)
    (accepted : Front.Accepted L vk c π) :
    let i := iBdep (hdrView P17B (hdrBytesB a.front))
    PhB.StaticB i.Ti0 i.Ti1 i.acc := by
  obtain ⟨f,_,_,_,_,he,_,ok,_⟩ := accepted.start
  have eq := Option.some.inj (he.symm.trans h.expanded)
  subst f
  simp only [V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨hg,_⟩,_⟩,_⟩,_⟩,h0⟩,h1⟩ := flag
  exact staticB hg h0 h1 (expanded_header h.expanded ok)

attribute [local irreducible] BEEP.select BEEP.Grid.dispatch stackOf stackPacked
theorem Paid.eligible (h : Paid a L π vk c u extra) (roots : Roots a L)
    (holds : Ring.Claim.Holds 21 a.cl.dec
      (fun v => stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block)) (bitsToNat v))) :
    GoodPB (iBdep (hdrView P17B (hdrBytesB a.front)))
      (stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block))) := by
  let i := primary u
  let r := packedPolicies extra u i
  let s := stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block))
  have low : IsLowB s := fun j _ => stackOf_low _ j
  have flag := (h.live i).bits.2.2
  have st := h.valid.static flag (h.live i).front
  have route : r.grid = BEEP.Grid.dispatch u := rfl
  obtain ⟨t,hist,tr⟩ := h.valid.before.trail h.valid.ver
  rw [Chain.target,ite_eq_right (by decide)] at hist
  have prior := prior_of hist tr.len
  have fixed := starts h.valid roots tr route i rfl rfl low st
  obtain ⟨out,rep,ok⟩ := h.valid.phase flag (q := s) holds
  exact BEEP.Grid.finish (f := r.issue i) h.valid.clean (h.live i).live low st (valid_trace h.valid)
    (Wire.seed_run h.valid.seed h.valid.anchored).2.2.2 prior fixed rep ok

end
end Packed674.Machine.Packet

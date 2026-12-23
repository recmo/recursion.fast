import JointCircuitGood
import JointCircuitTrace
import JointParse

namespace Packed674.JointInner.Circuit
open RecursionFast LeanVM.Parameters Lvm Lvm.KSponge Lvm6 Lvm6.Tower32
open Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.NodeB
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

theorem checked (x : Hdr) (q : Stack) (vk : Digest)
    (guard : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (key : x.vk = vk) (len : x.accIn.1.length = phiVarsBoth) (good : Good x q) :
    Checked vk x q (pairAt q) := by
  obtain ⟨l,r⟩ := components guard ks x q vk key len good
  obtain ⟨read,ha,hb⟩ := parse_headers q vk _ _ l.hdr r.hdr
  refine ⟨ha,hb,read,(sizes q).2.2.1,(sizes q).2.2.2,?_,?_,?_,?_⟩
  · intro e he
    exact (List.mem_append.mp he).elim (l.caps e) (r.caps e)
  · obtain ⟨a,la,sa,ea,pa⟩ := l.stream
    obtain ⟨b,lb,sb,eb,pb⟩ := r.stream
    rw [plans4_verified.2.2.2.2.2.2.1] at ea pa
    rw [plans4_verified.2.1] at eb pb
    have qa : ∀ i < 19771, a.getD i 0 = BF64.toBitVec (unpackStack32 q (29*2^15+i)) :=
      fun i hi => by rw [sa _ (by omega),stream_viewA _ _ hi]
    have qb : ∀ i < 27072, b.getD i 0 = BF64.toBitVec (unpackStack32 q (30*2^15+i)) :=
      fun i hi => by rw [sb _ (by omega),stream_viewB _ _ hi]
    have link := joined_stream qa qb ea eb (by rw [wordsBytes_length,la]; decide)
      (by rw [wordsBytes_length,lb]; decide)
    have sig := l.signed
    rw [trace_digest good.sponge (padding qa pa qb pb),link] at sig
    exact sig
  · rw [ha]; exact l.replay
  · rw [hb]; exact r.replay

end Packed674.JointInner.Circuit

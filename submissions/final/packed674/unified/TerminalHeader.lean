import UnifiedOuter

namespace Packed674.Unified.Terminal
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Subfield32.Fast
open Lvm6.Subfield32.Snd Packed674.Machine LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

/-- Only links to the public BEEP header are needed from the typed circuit.
    The public front check already hashes the final ordered pair. -/
structure Links (h : Header) (x : Hdr) : Prop where
  key : h.vk = x.vk
  previous : h.A = x.c'
  fresh : h.B = leafStmt x.h (2^17)

theorem bind_final {a : Packet} {π : Proof} {vk c : Digest} {L : Log} {h : Header}
    (accepted : Packed674.Front.Accepted L vk c π) (valid : a.Valid L π)
    (link : Links h (hdrView P17B (hdrBytesB a.front))) :
    h.vk = vk ∧ c = nodeStmt h.A h.B := by
  obtain ⟨f,_,_,_,_,he,_,ok,_⟩ := accepted.start
  have eq := Option.some.inj (he.symm.trans valid.expanded)
  subst f
  have hdr := expanded_header valid.expanded ok
  obtain ⟨_,hc,hvk,_⟩ := hdrB_of_ok hdr
  have len : (hdrView P17B (hdrBytesB a.front)).n.toNat = 2^17 :=
    (hdrView_of_checks P17B vk c _ (Bool.and_eq_true_iff.mp hdr).2).1.n_eq
  exact ⟨link.key.trans hvk, by rw [link.previous, link.fresh, hc, len]⟩

end Packed674.Unified.Terminal

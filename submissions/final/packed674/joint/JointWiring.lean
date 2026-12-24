import JointXReady
import JointTypedGood
import JointChecked
import JointFinish

namespace Packed674.JointInner.Circuit
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Tower32 Lvm6.V
open Lvm6.Subfield32.Fast Lvm6.Subfield32.Snd LeanVM.Parameters
open Packed674.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

theorem col_eq (q : Stack) : SPB.colOfB q = col q := by
  funext i
  simp only [SPB.colOfB, col, SPB.mem_contRowsB, cont, decide_eq_true_eq]
  rfl

theorem sponge_of {q : Stack} (h : SPB.SGoodB q) : Sponge (unpackStack32 q) := by
  unfold SPB.SGoodB at h
  rw [col_eq] at h
  exact ⟨fun m hm r hr => h.1 m hm r (lt_of_lt_of_le hr (by decide)),
    fun l hl r hr => h.2 l hl r (lt_of_lt_of_le hr (by decide))⟩

/-- Both typed proofs and the single signed trace are read from the same
    stack recovered by the terminal extractor. -/
theorem wiring (vk : Digest) : View.Wiring vk Binding.extra := by
  intro L π c a u flag accepted paid e paths
  have eligible := paid.eligible e (paid.holds e paths)
  obtain ⟨f,_,_,_,_,he,_,ok,_⟩ := accepted.start
  have eq := Option.some.inj (he.symm.trans paid.valid.expanded)
  subst f
  obtain ⟨_,_,hvk,hx⟩ := hdrB_of_ok (expanded_header paid.valid.expanded ok)
  simp only [V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨hg,hk⟩,_⟩,_⟩,_⟩,h0⟩,h1⟩ := flag
  exact ⟨_, checked _ _ _ hg hk hvk hx (good_of_typed (regBoundsChkB_sound h0)
    (regBoundsChkB_sound h1) (sponge_of eligible.1) eligible.2)⟩

end Packed674.JointInner.Circuit

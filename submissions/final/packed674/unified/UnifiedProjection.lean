import UnifiedTranscript
import UnifiedWitness

namespace Packed674.Unified
open RecursionFast Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Asm
set_option autoImplicit false

/-- The decoder's input contains no external verification key. -/
def projectStack (decode : Header → Log → Option Stack) (h : Header) (L : Log) : Option Witness :=
  (decode h L).map (witnessOf (nodeHeader h))

theorem project_decoded (S : Submission) (vk c : Digest) (π : Proof) (L : Log)
    (check : Header → List NV4 → Bool) (decode : Header → Log → Option Stack)
    (hMono : ∀ c p, VInner4Acc vk c p = true → S.acc vk c p = true)
    (hGuard : guardInner4All = true) (hKs : ksRegAffInner4B = true)
    (recover : ∀ h, parse π = some h → h.vk = vk → validHeader h = true →
      (replay check h).runLog L = some true →
      ∃ q, decode h L = some q ∧ jointOK (nodeHeader h) (treeHeader h) q)
    (ok : (verify (replay check) vk c π).runLog L = some true) :
    ∃ w, extract (projectStack decode) c π L = some w ∧ RecursionFast.Rel (S.acc vk) c w := by
  refine project_log S _ _ vk c π L ?_ ok
  intro h read key accepted
  have valid : validHeader h = true := by
    cases hv : validHeader h
    · simp [replay, hv, OProg.runLog] at accepted
    · rfl
  obtain ⟨q,hq,good⟩ := recover h read key valid accepted
  simp only [validHeader, Bool.and_eq_true, decide_eq_true_eq] at valid
  refine ⟨witnessOf (nodeHeader h) q, by simp [projectStack,hq],
    witness_good S h _ _ q ?_ hGuard hKs rfl ?_ valid.1.2 valid.2 good⟩
  · rw [key]; exact hMono
  · simp [nodeHeader]

end Packed674.Unified

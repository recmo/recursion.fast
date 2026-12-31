import Branch76
import ExtractChild76Align
import ExtractChild76Ok
import ExtractChild76Output

namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert Lvm6.FD
open Packed674 Packed674.Machine Lvm.Nb Lvm6.Inner4Ary
open Packed674.ExtractChild76
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Asm Lvm6.V
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

variable {plan : Option Checked} {code : XIR} {projected : Extract}
  {vk c : Digest} {pi : Proof} {L : Log}

-- A common arithmetic stack for both projections. The storage clause
-- is needed only on the contract's bounded input tapes.
def StackRecovery (vk c : Digest) (pi : Proof) (L : Log) : Prop :=
  ∀ h, Unified.parse pi = some h → h.wire = pi → h.vk = vk →
    h.wire.size = 161872 → ∀ ns : NS4, WalkEnd h L ns →
    runVF4 (ofVF (Trial.Replay.program76 (Unified.nodeHeader h) (Unified.treeHeader h))) h.wire ns.acc = true →
    ns.off = 161872 → ns.caps = [(952,22,6,776),(68904,20,6,1024)] →
    List.Forall₂ (XSpec.NV4MatchesSrc4 ExtractChild76.query h.wire L) ns.acc.reverse sources →
    ∃ q, Unified.jointOK (Unified.nodeHeader h) (Unified.treeHeader h) q ∧
      (InDomFinal c pi L → ∀ s : X.St, Inv s.M → s.o = #[] →
        XB.mem6B + mpwX * (extractorInput c pi L).length ≤ s.M.size →
        let I := (extractorInput c pi L).toArray
        Stores (semXIR I descent (semXIR I ExtractChild76.front s)) q)

theorem child_stack (hs : isS pi = true) (hb : Cert.isB pi = false)
    (tag : Unified.tag pi = true)
    (ok : (Unified.verify Trial.Replay.replay76 vk c pi).runLog L = some true)
    (recover : StackRecovery vk c pi L) :
    ∃ w, extract plan decoder code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w := by
  obtain ⟨h,read,wire,key,_,member,sz,run⟩ := child_header ok
  obtain ⟨size,left,right,ns,det,check,guard,ks,off,caps,events⟩ := align_run h L run
  obtain ⟨q,joint,stored⟩ := recover h read wire key size ns det check off caps events
  let S := candidate plan decoder code projected
  have eq : S.acc = accV (program plan) := acc_eq (program plan) _ rfl rfl
  obtain ⟨a,children,n,b⟩ := Unified.witness_good S h _ _ q
    (by rw [eq]; exact inner_accepts plan h.vk) guard ks rfl (by simp [Unified.nodeHeader])
    left right joint
  rw [key] at children
  obtain ⟨w,select,rel⟩ := Joint.project_sound (Rel (S.acc vk)) h.A h.B c
    (Unified.witnessOf (Unified.nodeHeader h) q).toChildren.wit
    (.leaf (Unified.witnessOf (Unified.nodeHeader h) q).xs)
    ⟨a,children⟩ ⟨by rw [n]; decide,b⟩ member
  rw [eq] at rel
  refine child_branch hs hb tag ok ⟨w,rel⟩ ?_
  intro hd s inv empty mem
  let I := (extractorInput c pi L).toArray
  let u := semXIR I ExtractChild76.front s
  let t := semXIR I descent u
  have hi : Inv t.M := inv_sem I structural.1.2.1 (inv_sem I structural.1.1 inv)
  have he : t.o = #[] := (sem_oF I descent u no_out.2.1).trans
    ((sem_oF I ExtractChild76.front s no_out.1).trans empty)
  have space : 2^36 ≤ t.M.size := by
    have e : t.M.size = s.M.size := (size_sem ..).trans (size_sem ..)
    rw [e]; exact (Nat.le_add_right XB.mem6B _).trans mem
  obtain ⟨vi,vo,vz,cols⟩ := split_stores I t q hi space (stored hd s inv empty mem)
  refine ⟨w,?_,rel⟩
  simp only [decoder,semXIR_seq]
  have answer := Unified.Machine.output_sem76 c pi L h read sz member _ q vi (vo.trans he)
    (by rw [vz]; exact space) cols
  dsimp only [t,u,I] at answer
  exact Eq.trans answer select

end Trial.Entry.Public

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

-- Keep the two subprograms abstract while composing their semantics.
-- This avoids reducing the entire concrete descent in the kernel.
theorem decode_stack76 (f d prog : XIR)
    (hp : prog = .seq f (.seq d (.seq (splitCols 256) Unified.Machine.output)))
    (wf : WF f) (wd : WF d)
    (nf : hasOutF f = false) (nd : hasOutF d = false)
    (h : Unified.Header) (q : Stack)
    (read : Unified.parse pi = some h) (sz : pi.size = 161872)
    (member : c = h.A ∨ c = h.B)
    (s : X.St) (inv : Inv s.M) (empty : s.o = #[])
    (mem : XB.mem6B + mpwX * (extractorInput c pi L).length ≤ s.M.size)
    (stored : let I := (extractorInput c pi L).toArray
              Stores (semXIR I d (semXIR I f s)) q) :
    let w := Unified.witnessOf (Unified.nodeHeader h) q
    decodeWit (semXIR (extractorInput c pi L).toArray prog s).o.toList =
      Joint.project h.A h.B c w.toChildren.wit (.leaf w.xs) := by
  let I := (extractorInput c pi L).toArray
  let u := semXIR I f s
  let t := semXIR I d u
  have hi : Inv t.M := inv_sem I wd (inv_sem I wf inv)
  have he : t.o = #[] := (sem_oF I d u nd).trans
    ((sem_oF I f s nf).trans empty)
  have space : 2^36 ≤ t.M.size := by
    have e : t.M.size = s.M.size := (size_sem ..).trans (size_sem ..)
    rw [e]; exact (Nat.le_add_right XB.mem6B _).trans mem
  obtain ⟨vi,vo,vz,cols⟩ := split_stores I t q hi space stored
  simp only [hp,semXIR_seq]
  have answer := Unified.Machine.output_sem76 c pi L h read sz member _ q vi (vo.trans he)
    (by rw [vz]; exact space) cols
  dsimp only [t,u,I] at answer
  exact answer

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
  exact ⟨w,(decode_stack76 (L := L) ExtractChild76.front descent decoder rfl
    structural.1.1 structural.1.2.1 no_out.1 no_out.2.1 h q read sz member s inv empty mem
    (stored hd s inv empty mem)).trans select,rel⟩

end Trial.Entry.Public

import ExtractChild76Branch
import ExtractChild76Descent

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

open Lvm6.Subfield32.Static

theorem stack_recovery (clean : ¬FullBad L) (goal : ExtractChild76.Goal vk pi L) :
    StackRecovery vk c pi L := by
  intro h read wire key sz ns det check off caps events
  obtain ⟨ev,hist,q,joint,w,σ,N,hw,hop,agree⟩ :=
    goal h read wire key sz ns det check off caps events
  refine ⟨q,joint,?_⟩
  intro hd s inv empty mem I
  rw [wire] at events sz
  obtain ⟨hf, cm⟩ := history_rows caps events hist
  have space : 2^36 ≤ s.M.size := (Nat.le_add_right XB.mem6B _).trans mem
  have hsz : ExtractChild76.logBase + L.length + L.length ≤ s.M.size := by
    have hlog : 5 * L.length ≤ (extractorInput c pi L).length := by
      have := length_logEntries L
      rw [tape_eq]; simp only [List.length_append, logWords, List.length_cons]; omega
    simp only [XB.mem6B, mpwX, ExtractChild76.logBase] at mem ⊢
    omega
  obtain ⟨rs0,o0,rs1,sc,g0,tf,g1,a1,c1,mi,mo,ms,r0,r1,ch0,hi,ch1,scalar⟩ :=
    load_opening (c := c) (w := w) (σ := σ) sz hd.2.1 hd.2.2
      (Lvm6.BipBridge.notStateHit_of_notFullBad clean) hf ⟨N,hop⟩ s inv empty hsz
  obtain ⟨U,deg,agreeU,weight,_,_,_,stored⟩ :=
    descent_sem (I := I) (rs0 := rs0) (o0 := o0) (rs1 := rs1) (sc := sc)
      cm hw g0 tf g1 a1 c1 _ mi mo (ms.symm ▸ space) r0 r1 ch0 hi ch1 scalar
  rw [agree U deg agreeU weight]
  exact stored

theorem child_sound (hs : isS pi = true) (hb : Cert.isB pi = false)
    (tag : Unified.tag pi = true)
    (ok : (Unified.verify Trial.Replay.replay76 vk c pi).runLog L = some true)
    (clean : ¬FullBad L) (goal : ExtractChild76.Goal vk pi L) :
    ∃ w, extract plan decoder code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w :=
  child_stack hs hb tag ok (stack_recovery clean goal)

end Trial.Entry.Public

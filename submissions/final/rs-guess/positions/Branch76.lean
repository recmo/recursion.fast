import Certificate76

namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert
open Packed674 Packed674.Machine Lvm.Nb Lvm6.Inner4Ary
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

variable {plan : Option Checked} {child code : XIR} {projected : Extract}
  {vk c : Digest} {pi : Proof} {L : Log}

theorem child_header (ok : (Unified.verify Trial.Replay.replay76 vk c pi).runLog L = some true) :
    ∃ h, Unified.parse pi = some h ∧ h.wire = pi ∧ h.vk = vk ∧
      Unified.readDigestAt pi 72 = vk ∧ (c = h.A ∨ c = h.B) ∧ pi.size = 161872 ∧
      (Trial.Replay.replay76 h).runLog L = some true := by
  unfold Unified.verify at ok
  cases read : Unified.parse pi with
  | none => simp [read,OProg.runLog] at ok
  | some h =>
    simp only [read,Joint.select] at ok
    split at ok
    next key =>
      split at ok
      next member =>
        have fields : h.wire = pi ∧ h.vk = Unified.readDigestAt pi 72 := by
          unfold Unified.parse at read
          split_ifs at read
          cases Option.some.inj read
          exact ⟨rfl,rfl⟩
        refine ⟨h,rfl,fields.1,key,fields.2.symm.trans key,member,?_,ok⟩
        rw [← fields.1]
        dsimp only [Trial.Replay.replay76] at ok
        split at ok
        next valid =>
          simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
          exact valid.1.1.1
        · simp [OProg.runLog] at ok
      · simp [OProg.runLog] at ok
    · simp [OProg.runLog] at ok

theorem child_branch (hs : isS pi = true) (hb : Cert.isB pi = false)
    (tag : Unified.tag pi = true)
    (ok : (Unified.verify Trial.Replay.replay76 vk c pi).runLog L = some true)
    (existsW : ∃ w, Rel (accV (program plan) vk) c w)
    (decode : InDomFinal c pi L → ∀ s : St, Inv s.M → s.o = #[] →
      XB.mem6B + mpwX * (extractorInput c pi L).length ≤ s.M.size →
      ∃ w, decodeWit (semXIR (extractorInput c pi L).toArray child s).o.toList = some w ∧
        Rel (accV (program plan) vk) c w) :
    ∃ w, extract plan child code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w := by
  obtain ⟨_,_,_,_,key,_,sz,_⟩ := child_header ok
  unfold extract PublicMachine.E
  by_cases hd : InDomFinal c pi L
  · have small : pi.size < 2^64 := by rw [sz]; decide
    rw [ite_eq_left hd,branch_den code (PublicMachine.combined child) hs hb
      (by rw [sz]; decide) small,ite_eq_right Bool.false_ne_true]
    let inp := extractorInput c pi L
    let s := initStFinal inp
    have inv : Inv s.M := initStFinal_inv inp
    have test := (PublicMachine.check_sem c pi L s inv small).mpr sz
    rw [PublicMachine.combined,semXIR_seq,semXIR_ite,ite_eq_right test]
    let z := semXIR inp.toArray PublicMachine.checkLength s
    have mem : z.M.size = XB.mem6B + mpwX * inp.length := (size_sem ..).trans (initStFinal_size inp)
    have empty : z.o = #[] := (sem_o inp.toArray PublicMachine.checkLength s (by decide)).trans
      (initStFinal_o inp)
    exact decode hd z (inv_sem _ PublicMachine.check_wf inv) empty mem.symm.le
  · rw [ite_eq_right hd,outside,ite_eq_left hs,ite_eq_left tag,key]
    let S := candidate plan child code projected
    have eq : S.acc = accV (program plan) := acc_eq (program plan) _ rfl rfl
    rw [← eq] at existsW ⊢
    exact search_spec_acc (A := S.acc) (vk := vk) (c := c)
      (fun _ _ hp => sFits_of_acc (S := S) (by change 16384 ≤ 2^16; decide) hp) existsW

theorem terminal_branch (hs : isS pi = true) (hb : Cert.isB pi = true)
    (pos : 0 < pi.size)
    (decode : InDomFinal c pi L →
      let inp := extractorInput c pi L
      ∃ w, decodeWit (semXIR inp.toArray code (initStFinal inp)).o.toList = some w ∧
        Rel (accV (program plan) vk) c w)
    (large : ¬ InDomFinal c pi L →
      ∃ w, projected c pi L = some w ∧ Rel (accV (program plan) vk) c w) :
    ∃ w, extract plan child code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w := by
  unfold extract PublicMachine.E
  by_cases hd : InDomFinal c pi L
  · have small : pi.size < 2^64 := lt_of_le_of_lt hd.1 (by unfold outCap; decide)
    rw [ite_eq_left hd,branch_den code (PublicMachine.combined child) hs hb pos small,ite_eq_left rfl]
    exact decode hd
  · have tags : Unified.tag pi = false ∧ JointInner.tag pi = false := by
      simp only [Cert.isB,beq_iff_eq] at hb
      simp [Unified.tag,JointInner.tag,hb]
    rw [ite_eq_right hd,outside,ite_eq_left hs,tags.1,tags.2,
      ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,ite_eq_left hb]
    exact large hd

end Trial.Entry.Public

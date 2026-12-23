import JointXBranch
import JointDispatch

namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm.Nb Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
attribute [local irreducible] semXIR initStFinal decoder selector checkLength projections lift

theorem parsed_pair {π : Proof} {p : Pair} (h : parse π = some p) :
    π.size = 225256 ∧ p.left = Front.component false π ∧ p.right = Front.component true π := by
  unfold parse at h
  split at h
  · cases h
  next ok =>
    have sz : π.size = 225256 := by
      by_contra hn
      simp [hn] at ok
    refine ⟨sz,?_⟩
    dsimp only at h
    split at h
    · cases h; exact ⟨rfl,rfl⟩
    · cases h

theorem joint_from {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ : μI_inner4 L < 1)
    (ok : (verify vk c π).runLog L = some true) (hd : InDomFinal c π L)
    (start : St) (inv : Inv start.M) (empty : start.o = #[])
    (space : XB.mem6B + mpwX * (extractorInput c π L).length ≤ start.M.size) :
    π.size ≠ 166408 ∧
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray decoder start).o.toList = some w ∧ Rel (accV succinct vk) c w := by
  unfold verify at ok
  cases h : parse π with
  | none => simp [h,OProg.runLog] at ok
  | some p =>
    simp only [h,Joint.select] at ok
    split at ok
    · next member =>
      obtain ⟨sz,l,r⟩ := parsed_pair h
      refine ⟨by rw [sz]; decide, ?_⟩
      obtain ⟨a,b⟩ := (core_log vk p L).mp ok
      rw [l] at a
      rw [r] at b
      have mode : u64At (Front.component true π) 8 = 0 := by
        have v := parsed h
        simp only [valid,Bool.and_eq_true,beq_iff_eq] at v
        rw [← r]; exact v.2
      let inp := extractorInput c π L
      let s := semXIR inp.toArray checkLength start
      let z := semXIR inp.toArray selector s
      have hs : Inv s.M := inv_sem _ check_wf inv
      have hz : Inv z.M := inv_sem _ selector_wf hs
      have ho : z.o = #[] := by
        unfold z s
        rw [sem_o _ _ _ selector_facts.2.1,sem_o _ _ _ (by simp [checkLength,readAt,hasOut])]
        exact empty
      have hm : XB.mem6B + mpwX * inp.length ≤ z.M.size := by
        simpa only [z,s,size_sem] using space
      have hlen := (check_sem c π L start inv
        (by rw [sz]; decide)).mpr sz
      have hsB := select_sem vk p.b c π L s hs sz hd.2.2 mode b
      rw [decoder,semXIR_seq,semXIR_ite,ite_eq_right hlen,projections,semXIR_seq,semXIR_ite]
      by_cases hc : c = p.b
      · rw [ite_eq_right (hsB.mpr hc)]
        rw [← hc] at b
        exact projection true hfb hμ b sz hd z hz ho hm
      · have zero := not_ne_iff.mp (mt hsB.mp hc)
        rw [ite_eq_left zero]
        rw [← member.resolve_right hc] at a
        exact projection false hfb hμ a sz hd z hz ho hm
    · simp [OProg.runLog] at ok

theorem joint_in_domain {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ : μI_inner4 L < 1)
    (ok : (verify vk c π).runLog L = some true) (hd : InDomFinal c π L) :
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray decoder
      (initStFinal (extractorInput c π L))).o.toList = some w ∧ Rel (accV succinct vk) c w :=
  (joint_from hfb hμ ok hd _ (initStFinal_inv _) (initStFinal_o _)
    (initStFinal_size _).symm.le).2

theorem ordinary_from {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ : μI_inner4 L < 1)
    (ok : (inner vk c π).runLog L = some true) (hd : InDomFinal c π L)
    (start : St) (inv : Inv start.M) (empty : start.o = #[])
    (space : XB.mem6B + mpwX * (extractorInput c π L).length ≤ start.M.size) :
    π.size ≠ 166408 ∧
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray decoder start).o.toList = some w ∧ Rel (accV succinct vk) c w := by
  let inp := extractorInput c π L
  let s := semXIR inp.toArray checkLength start
  have hs : Inv s.M := inv_sem _ check_wf inv
  have ho : s.o = #[] := (sem_o _ checkLength start (by simp [checkLength,readAt,hasOut])).trans (empty)
  have hm : XB.mem6B + mpwX * inp.length ≤ s.M.size := by
    simpa only [s,size_sem] using space
  obtain ⟨ne,done⟩ := branch hfb hμ ok hd.2.1 hd.2.2 s hs ho hm
  refine ⟨ne.2, ?_⟩
  have zero := not_ne_iff.mp (mt (check_sem c π L start inv
    (lt_of_le_of_lt hd.1 (by unfold outCap; decide))).mp ne.1)
  rw [decoder,semXIR_seq,semXIR_ite,ite_eq_left zero]
  exact done

theorem ordinary_in_domain {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ : μI_inner4 L < 1)
    (ok : (inner vk c π).runLog L = some true) (hd : InDomFinal c π L) :
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray decoder
      (initStFinal (extractorInput c π L))).o.toList = some w ∧ Rel (accV succinct vk) c w :=
  (ordinary_from hfb hμ ok hd _ (initStFinal_inv _) (initStFinal_o _)
    (initStFinal_size _).symm.le).2

end Packed674.JointInner.View

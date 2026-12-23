import JointXSelector

namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem request_eq (c : Digest) (π : Proof) (L : Log) :
    request (extractorInput c π L).toArray = packBytes c.toList := by
  have eq : request (extractorInput c π L).toArray =
      (List.range 4).map (fun i => (extractorInput c π L).toArray.getD i 0) := by rfl
  rw [eq]
  refine List.ext_getElem (by rw [List.length_map,List.length_range,packBytes_digest_length]) ?_
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,getD_toArray,tape_prefix _ _ _ _ (by
    rw [packBytes_digest_length] at hj; exact hj),List.getD_eq_getElem _ _ hj]

private theorem prefix_eq (π : Proof) (n : Nat) :
    (⟨(π.data.toList.take n).toArray⟩ : ByteArray) = π.extract 0 n := by
  apply ByteArray.ext
  apply Array.ext'
  simp [List.extract_eq_take_drop]

private theorem mode_eq (π : Proof) (n : Nat) (hn : 16 ≤ n) :
    Lvm.u64At (π.extract 0 n) 8 = Lvm.u64At π 8 := by
  rw [← prefix_eq,← Lvm6.toNat_rdU64]
  have eq : (rdU64 π.data.toList 8).toNat = Lvm.u64At π 8 := by simp [Lvm6.toNat_rdU64]
  rw [← eq,toNat_rdU64',toNat_rdU64']
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [getD_take' _ (by omega)]

theorem hash_accept (vk b c : Digest) (π : Proof) (L : Log) (s : St) (hs : Inv s.M)
    (mode : Lvm.u64At π 8 = 0)
    (ok : (inner vk b π).runLog L = some true) :
    lanes (semXIR (extractorInput c π L).toArray leafHash s) = packBytes b.toList := by
  obtain ⟨_,size,hdr,_,_⟩ := VInner4Fast_guardGate_accept ok
  have hlen : 56 ≤ modeHdrLen4 π := by unfold modeHdrLen4; split <;> decide
  unfold hdrOkWith4 at hdr
  simp only [mode_eq _ _ (show 16 ≤ modeHdrLen4 π by omega),mode,beq_self_eq_true,
    ite_true,Bool.and_eq_true,decide_eq_true_eq] at hdr
  have eq := hdr.2.2.2
  rw [hdr.2.1] at eq
  rw [eq]
  apply hash_sem _ _ hs _ _ _ _ (by decide)
  · intro i hi
    have d := tape_digest (c := c) (L := L) (o := 24) (by decide) hlen size hi
    rw [rdD_eq,prefix_eq] at d
    exact d
  · have d := tape_u64 (c := c) (L := L) (o := 16) (by decide) (by omega) size
    rw [Lvm6.toNat_rdU64,prefix_eq,hdr.2.1] at d
    exact d

theorem select_sem (vk b c : Digest) (π : Proof) (L : Log) (s : St) (hs : Inv s.M)
    (size : π.size = 225256) (ht : (extractorInput c π L).length ≤ 2^64)
    (mode : Lvm.u64At (Front.component true π) 8 = 0)
    (ok : (inner vk b (Front.component true π)).runLog L = some true) :
    rd (semXIR (extractorInput c π L).toArray selector s).M 80 ≠ 0 ↔ c = b := by
  rw [selector,sem (tape_matches true c L size ht) _ selector_facts.2.2.2 s hs.1,
      semXIR_seq,compare_sem _ _ (by rw [size_sem]; exact hs.1),request_eq,
      hash_accept vk b c _ L s hs mode ok]
  exact ⟨packBytes_digest_inj,fun h => h ▸ rfl⟩

end Packed674.JointInner.View

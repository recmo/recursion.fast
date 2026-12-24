import PackedExtChainRecover

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

attribute [local irreducible] slots

def virtual (π front : Proof) := virtualPrefix π front ++ π.extract 18264 π.size

theorem virtualPrefix_size {π front : Proof} (hp : 17232 ≤ π.size) (hf : front.size = 7256) :
    (virtualPrefix π front).size = 18264 := by
  simp only [virtualPrefix,ByteArray.size_append,ByteArray.size_extract]; omega

theorem virtual_size {π front : Proof} (hp : 18264 ≤ π.size) (hf : front.size = 7256) :
    (virtual π front).size = π.size := by
  rw [virtual,ByteArray.size_append,virtualPrefix_size (by omega) hf,ByteArray.size_extract]
  omega

theorem recover_sem (c : Digest) (p front : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 2283 ≤ s.M.size)
    (h : Front.expand p = some front) (sz : front.size = 7256) :
    let v := semXIR (extractorInput c p L).toArray recover s
    Dense.virtualOf p v = virtual p front ∧
    ∀ z, regs ≤ z → (z < denseBase ∨ denseBase + 2283 ≤ z) → rd v.M z = rd s.M z := by
  let I := (extractorInput c p L).toArray
  let v := semXIR I recover s
  have hp' : 17232 ≤ p.size := by unfold shortFrontBytes at hp; omega
  have len := virtualPrefix_size hp' sz
  have he : Dense.prefixWords v = packBytes (virtualPrefix p front).data.toList := by
    apply List.ext_getElem
    · rw [Dense.prefixWords_length,packBytes_length,Array.length_toList,ByteArray.size_data,len]
    intro j hj hk
    rw [Dense.prefixWords_length] at hj
    change j < 2283 at hj
    rw [← List.getD_eq_getElem _ 0 hk,alignedWord _ (by omega),← full_prefix p front hp' h sz,
      extract_unpacked _ _ (by rw [slots_length]; exact hj)]
    simp only [Dense.prefixWords,List.getElem_map,List.getElem_range]
    exact recover_word c p L s hp hs hz hj
  constructor
  · change Dense.virtualOf p v = _
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [Dense.virtualOf,he,VTw.wordsBytes_packBytes,VTw.eB]
    have hpad : VTw.pad8 (virtualPrefix p front).data.toList.length -
        (virtualPrefix p front).data.toList.length = 0 := by
      rw [Array.length_toList,ByteArray.size_data,len]; decide
    simp only [hpad,List.replicate_zero,List.append_nil,bArr,List.toList_toArray,virtual,
      ByteArray.data_append,Array.toList_append,ByteArray.data_extract,Array.toList_extract,
      List.extract_eq_take_drop,Dense.logicalFrontB]
    rw [List.take_of_length_le (by simp)]
  · intro z hr hn
    let t := semXIR I (recoverList slots.zipIdx) s
    have ht : Inv t.M := inv_sem I (prefix_fold_wf _) hs
    have fit : crossAddr < t.M.size := by unfold t; rw [size_sem]; unfold crossAddr; omega
    refine ((patch_sem I t ht fit).2 z hr (by unfold crossAddr; omega)).trans ?_
    apply recoverList_other I slots.zipIdx s hs (fits _ hz) z hr
    intro e he
    rw [List.mem_zipIdx_iff_getElem?] at he
    have hi := (List.getElem?_eq_some_iff.mp he).1
    rw [slots_length] at hi
    unfold Dense.denseWordsB at hi
    omega

end Packed674.Machine.Chain

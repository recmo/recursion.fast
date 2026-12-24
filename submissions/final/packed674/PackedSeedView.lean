import PackedDispatch
import PackedRootEntry
import PackedBEEPForward

namespace Packed674.Wire
open RecursionFast Lvm Lvm.FS
set_option maxRecDepth 6000

theorem seed_suffix (c : Cursor) (hn : c.k + 40 ≤ c.pi.size) :
    win (seedQuery c) ((seedQuery c).size-40) = seedRoot c := by
  let cap := c.pi.extract c.k (c.k+32)
  let nonce := c.pi.extract (c.k+32) (c.k+40)
  have hc : cap.size = 32 := by unfold cap; rw [ByteArray.size_extract]; omega
  have h8 : nonce.size = 8 := by unfold nonce; rw [ByteArray.size_extract]; omega
  have root : (seedRoot c).toList = cap.data.toList := by
    apply List.ext_getElem
    · simp [show cap.data.size = 32 from hc]
    intro i hi hj
    have hl : i < cap.size := by simpa using hj
    simp only [seedRoot,Vector.getElem_toList,Vector.getElem_ofFn]
    exact getElem!_pos cap i hl
  let pre := digestBytes c.st ++ c.pending
  have eq : seedQuery c = pre ++ (cap ++ nonce) := by
    simp only [seedQuery,pre,cap,nonce,ByteArray.append_assoc]
  have len : pre.data.toList.length = pre.size := by simp
  rw [eq,ByteArray.size_append,@ByteArray.size_append cap nonce,hc,h8,
    show pre.size + (32+8) - 40 = pre.data.toList.length by omega]
  unfold win qb
  rw [@ByteArray.data_append pre (cap ++ nonce),Array.toList_append,List.drop_left,ByteArray.data_append,
    Array.toList_append,← root,Scheme.dg_toList_append]

end Packed674.Wire

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 6000

def frozenPrefix (pre : Log) (root : Digest) :=
  pre.take ((pre.map Prod.snd).idxOf root + 1)

variable {L pre tail : Log} {j : Fin L.length} {l : Layer} {root a : Digest} {q : ByteArray}

theorem frozen_prefix (e : RootEntry l L root j) (eq : L = (pre ++ [(q,a)]) ++ tail)
    (early : j.val < pre.length) : frozenPrefix pre root = L.take (j.val+1) := by
  have sub : pre = L.take pre.length := by rw [eq,List.append_assoc,List.take_left]
  have mem : root ∈ pre.map Prod.snd := by
    obtain ⟨x,y,h⟩ := e.query
    rw [sub]
    exact List.mem_map.mpr ⟨_,List.mem_iff_getElem.mpr ⟨j.val,by simp; omega,
      by rw [List.getElem_take,h]⟩,rfl⟩
  let i := (pre.map Prod.snd).idxOf root
  have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
  have val : pre[i].2 = root := by
    simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  have get : pre[i] = L[i]'(by rw [eq]; simp; omega) := by
    have h : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← h]
    rw [List.getElem_take]
  rw [get] at val
  have same := congrArg Fin.val (e.unique ⟨i,by rw [eq]; simp; omega⟩ val)
  change pre.take (i+1) = _
  change i = j.val at same
  rw [same,sub,List.take_take,min_eq_left early]

end
end Packed674.Machine

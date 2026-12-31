import LinkConstant76
import PrivateOpening

namespace Trial.Entry.Capture.LinkFold
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring32 Lvm6.Ring
open Lvm6.Balanced Packed674 Packed674.BEEP Packed674.Columns14.Internal
open Packed674.Shared.PrivateGrid
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192
noncomputable section

theorem link_mem (i : Nat) (hi : i < 6) : linkBlock i ∈ blocks.toList := by
  rw [link_blocks]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem low_address (b : B) (hb : b ∈ blocks.toList) (m : Nat) (pos : 0 < m)
    (hm : m < b.addr.size) : accStart ≤ b.addr.getD m 0 := by
  by_cases h : Algebra.rest m = 0
  · have hw : b.width ∈ Columns14.Internal.widths :=
      Algebra.physical_layout.1 ▸ List.mem_map_of_mem hb
    have le : b.width ≤ 8 := by simp [Columns14.Internal.widths] at hw; omega
    have ok := Algebra.physical_layout.2.2.1 b hb
    simp only [correct,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
    have cap : 2^b.width ≤ 256 := Nat.pow_le_pow_right (by decide) le
    have size := ok.1.1
    let k := (m &&& (m ^^^ (m-1))).log2
    have eq : m = 2^k := Algebra.low_bit ⟨m,by omega⟩ pos h
    have hk : k < b.width := by
      by_contra! hle
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    rw [eq,ok.2 k hk]
    omega
  · have mem : b.addr.getD m 0 ∈ blocks.toList.flatMap allocated := by
      exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨m,
        List.mem_filter.mpr ⟨List.mem_range.mpr hm,by simpa using h⟩,rfl⟩⟩
    rw [Algebra.physical_layout.2.2.2] at mem
    obtain ⟨j,_,hj⟩ := List.mem_map.mp mem
    omega

def inputWords (z : Idx → E2) (j : Nat) := stack z (393216+j)

theorem input_eq (z : Idx → E2) : oldLayout (inputWords z) = stack z ∘ moved76 := by
  funext a
  simp [oldLayout,inputWords,moved76,Nat.add_assoc]

theorem payload_eq (z : Idx → E2) (b : B) (hb : b ∈ blocks.toList) (cs : Array FE2)
    (m : Nat) (pos : 0 < m) (hm : m < b.addr.size) :
    payload z b cs m = maskTerm (stack z ∘ moved76) b cs m := by
  have ha := low_address b hb m pos hm
  have next : moved76 (b.addr.getD m 0+1) = moved76 (b.addr.getD m 0) + 1 := by
    unfold moved76; omega
  have eq : b.addr[m]! = b.addr.getD m 0 := by
    simp only [getElem!_pos b.addr m hm,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hm,
      Option.getD_some]
  rw [payload,maskTerm,Algebra.readCell,ite_eq_right (by omega : m ≠ 0),eq]
  simp only [pairAt,Compact.Matrix.embed,Function.comp_apply,next]

theorem mask_indices (b : B) :
    masks b = (List.range (b.addr.size-1)).map (fun i => i+1) := by
  apply List.ext_getElem (by simp [masks,Std.Legacy.Range.size])
  intro i hi hj
  simp [masks,Nat.add_comm]

open Finset in
theorem row_dot (z : Idx → E2) (b : B) (hb : b ∈ blocks.toList) (c : Array FE2)
    (hc : c.size = b.addr.size) :
    ((masks b).map (payload z b c)).sum + c[0]!.toE2 =
      Algebra.dot (c.toList.map FE2.toE2) (Algebra.readCell (pairAt (stack z ∘ moved76)) b) := by
  have good := Algebra.physical_layout.2.2.1 b hb
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at good
  have pos : 0 < b.addr.size := good.1.1.symm ▸ Nat.two_pow_pos _
  have split (f : Nat → E2) : ∑ i ∈ range b.addr.size, f i =
      (∑ i ∈ range (b.addr.size-1), f (i+1)) + f 0 := by
    exact (congrArg (fun n => ∑ i ∈ range n, f i) (show b.addr.size = b.addr.size-1+1 by omega)).trans
      (sum_range_succ' f _)
  rw [dot_sum,hc,split,show maskTerm (stack z ∘ moved76) b c 0 = c[0]!.toE2 by
    simp [maskTerm,Algebra.readCell]]
  rw [mask_indices,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  refine congrArg (· + c[0]!.toE2) (sum_congr rfl fun j hj => ?_)
  have := mem_range.mp hj
  exact payload_eq z b hb c (j+1) (by omega) (by omega)

theorem row_block (z : Idx → E2) (l : Link) (i : Nat) (hi : i < 6) (w p : List E2)
    (len : (linkBlock i).width ≤ p.length) (ok : aligned l (linkBlock i).offset w p) :
    row z l i + (linkConstant l (linkBlock i)).toE2 =
      blockValue (stack z ∘ moved76) (linkBlock i) w p := by
  have hb := link_mem i hi
  obtain ⟨size,_,coeff⟩ :=
    columns_spec l _ hb (stack z ∘ moved76) w p len ok (delta l i)
  have val := row_dot z _ hb _ size
  rw [columns_zero,coeff] at val
  exact val

theorem block_group (z : Nat → K) (sat : ∀ r ∈ physical, satisfied z (DynamicMatrix.translate r))
    (b : B) (hb : b ∈ blocks.toList) (w p : List E2) (len : b.width ≤ p.length) :
    blockValue (oldLayout z) b w p =
      Algebra.groupEval (Algebra.coords (Algebra.pointOf (oldLayout z) b) w (p.take b.width)) := by
  let a := Algebra.pointOf (oldLayout z) b
  let xs := Algebra.coords a w (p.take b.width)
  have size : a.length = b.width := Algebra.point_size _ _
  have n : (p.take b.width).length = b.width := by simp [Nat.min_eq_left len]
  have eq := size.trans n.symm
  have hx : xs.length = b.width := (Algebra.coords_size a w _ eq).trans n
  have ok := Algebra.physical_layout.2.2.1 b hb
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at ok
  have count : (Algebra.coefficients xs).length = b.addr.size := by
    rw [(Algebra.count xs).1,hx,ok.1.1]
  change Algebra.dot (Algebra.coefficients xs) _ = _
  rw [Algebra.dot,count]
  apply translated_group z sat b hb xs hx
  intro j hj
  dsimp only [xs]
  rw [Algebra.coord_at a w _ eq j (by omega)]
  simp [a,Algebra.pointOf]

theorem row_group (z : Idx → E2) (l : Link) (i : Nat) (hi : i < 6) (w p : List E2)
    (len : (linkBlock i).width ≤ p.length) (ok : aligned l (linkBlock i).offset w p)
    (sat : ∀ r ∈ physical, satisfied (inputWords z) (DynamicMatrix.translate r)) :
    row z l i + (linkConstant l (linkBlock i)).toE2 =
      Algebra.groupEval (Algebra.coords (Algebra.pointOf (stack z ∘ moved76) (linkBlock i))
        w (p.take (linkBlock i).width)) := by
  rw [row_block z l i hi w p len ok,← input_eq]
  exact block_group _ sat _ (link_mem i hi) w p len

end
end Trial.Entry.Capture.LinkFold

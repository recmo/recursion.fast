import UnifiedDot

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private theorem cube_bits : ∀ (k j : Nat), cubePtF k j = (bitsF j k : List FE2)
  | 0, _ => rfl
  | k+1, j => by
    rw [cubePtF,List.ofFn_succ,bitsF]
    congr 1
    · simp only [Fin.val_zero,Nat.testBit_zero]
      by_cases h : j%2 = 1 <;> simp [h]
    · rw [← cube_bits k (j/2),cubePtF]
      refine congrArg List.ofFn (funext fun i => ?_)
      simp only [Fin.val_succ,Nat.testBit_succ]

/-- The seven middle Boolean address bits select exactly one entry of
    the terminal polynomial. This works even for a short coefficient array. -/
theorem dot_at (lo hi : List FE2) (vs : Array FE2) (a : Nat) :
    dot7 (fun p => eqAtF p a) lo hi vs.toList =
      eqAtF lo a * eqAtF hi (a/2^lo.length/128) * vs.getD (a/2^lo.length%128) 0 := by
  let q := a/2^lo.length
  have he (j : Nat) (hj : j < 128) :
      eqAtF (lo ++ cubePtF 7 j ++ hi) a = eqAtF lo a *
        ((if q%128 = j then 1 else 0)*eqAtF hi (q/128)) := by
    rw [List.append_assoc,cube_bits,eqAtF_append,eqAtF_append,bitsF_length,
      eqAtF_mod (bitsF j 7) _,bitsF_length,
      eqAtF_bitsF_lt (m:=7) hj (Nat.mod_lt _ (by decide : 0 < 2^7)),show (2:Nat)^7 = 128 by decide]
  rw [dot7,sumR_eq_sum',sum_eq_single (q%128)]
  · rw [he _ (Nat.mod_lt _ (by decide)),ite_eq_left rfl,one_mul]
    simp only [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD,Array.getElem?_toList,q]
  · intro j hj hn
    rw [he _ (mem_range.mp hj),ite_eq_right (Ne.symm hn),zero_mul,mul_zero,zero_mul]
  · exact fun hn => absurd (mem_range.mpr (Nat.mod_lt q (by decide : 0 < 128))) hn

def pageDot (hi : List FE2) (vs : Array FE2) (page : Nat) :=
  eqAtFB hi (page/128) * vs.getD (page%128) 0

def stateDot (r lo hi : List FE2) (vs : Array FE2) : Nat → FE2 :=
  let low := lowPair id 7 r lo
  let tail := repeated r * eqAtFB lo 127
  let rh := r.drop 7
  fun l =>
    low * sumRangeFE2 20 (fun j => eqAtFB rh j * pageDot hi vs (20*l+j)) +
    tail * pageDot hi vs (20*l+19)

theorem dot_sum (n : Nat) (f : Nat → List FE2 → FE2) (lo hi s : List FE2) :
    dot7 (fun p => ∑ i ∈ range n, f i p) lo hi s =
      ∑ i ∈ range n, dot7 (f i) lo hi s := by
  simp only [dot7,sumR_eq_sum',sum_mul]
  rw [sum_comm]

theorem dot_page (lo hi : List FE2) (vs : Array FE2) (hlo : lo.length = 7)
    (u page : Nat) (hu : u < 128) :
    dot7 (fun p => eqAtF p (u+128*page)) lo hi vs.toList =
      eqAtF lo u * pageDot hi vs page := by
  rw [dot_at,eqAtF_mod lo (u+128*page),hlo,show (2:Nat)^7 = 128 by decide,
    show (u+128*page)%128 = u by omega,show (u+128*page)/128 = page by omega,
    pageDot, eqAtFB_eq,mul_assoc]

theorem stateDot_eq (r lo hi : List FE2) (vs : Array FE2) (l : Nat) (hlo : lo.length = 7) :
    stateDot r lo hi vs l = dot7 (fun p => stateLane r p l) lo hi vs.toList := by
  have blocksDot : dot7 (fun p => blocks r p l) lo hi vs.toList =
      lowPair id 7 r lo * sumRangeFE2 20 (fun j => eqAtFB (r.drop 7) j * pageDot hi vs (20*l+j)) := by
    simp only [blocks_eq,eqAtFB_eq]
    rw [dot_sum 2560 (fun x p => eqAtF r x * eqAtF p (l*rows+x)),
      show 2560 = 2^7*20 by decide,sum_range_mulW,sumRangeFE2_eq,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h := lowPair_eq id (fun _ _ => rfl) 7 j 0 r lo
    simp only [id_eq,Nat.mul_zero,add_zero, List.drop_eq_nil_of_le (le_of_eq hlo),
      eqAtF_nil,mul_one] at h
    rw [← mul_assoc, ← h, sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [dot7_scale,show l*rows+(u+2^7*j) = u+128*(20*l+j) by unfold rows; omega,
      dot_page _ _ _ hlo _ _ (mem_range.mp hu),mul_assoc]
  simp only [stateLane,eqAtFB_eq]
  rw [dot7_add,blocksDot,dot7_scale,
    show l*rows+2559 = 127+128*(20*l+19) by unfold rows; omega,
    dot_page _ _ _ hlo _ _ (by decide)]
  simp only [stateDot,eqAtFB_eq,mul_assoc]

end Packed674.Unified.Terminal.Grid

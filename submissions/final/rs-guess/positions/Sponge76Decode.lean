import Sponge76Stack

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 8192
noncomputable section

variable (z : Idx → E2)

theorem point_map (c : KClaimF) (k : Fin 32) :
    (c.point.map (invFrobFE2 k.val)).map FE2.toE2 =
      c.dec.point.map (invFrobE2 k.val) := by
  simp only [KClaimF.dec,List.map_map]
  exact List.map_congr_left fun x _ => toE2_invFrobFE2 k.val x

def laneAt (c : KClaimF) (k : Fin 32) (l m i n : Nat) :=
  let w := c.dec.weights.map (invFrobE2 k.val)
  eqAtF (c.dec.point.map (invFrobE2 k.val)) (4096*m+i) *
    (SPB.encK w l 0 * ofK2 (Bridge.unpack z (2*n)) +
     SPB.encK w l 1 * ofK2 (Bridge.unpack z (2*n+1)))

theorem laneAt_eq (r : Result) (top : Bool) (k : Fin 32) (l : Nat)
    (len : (choose r top).point.length = 15) (hl : l < 25)
    (m i n : Nat) (hm : m < 6) (hi : i < 4096) :
    let a := side ((endpoints r).read k.val) top
    (src a i).toE2 * laneWord z a m l n = laneAt z (choose r top) k l m i n := by
  let pt := (choose r top).dec.point.map (invFrobE2 k.val)
  have ht : (pt.take 12).length = 12 := by simp [pt,KClaimF.dec,len]
  have h := eqAtF_append (pt.take 12) (pt.drop 12) (4096*m+i)
  rw [List.take_append_drop,ht,eqAtF_mod (pt.take 12),ht,show 2^12=4096 by decide,
      show (4096*m+i)%4096=i by omega,show (4096*m+i)/4096=m by omega] at h
  dsimp only [laneAt]
  rw [point_eq r top k len,coeffRow,eqAtFB_eq,toE2_eqAtF,List.map_take,point_map,
    laneWord_dec z r top k m l n hm hl,h,mul_assoc]

def laneDecoded (top : Bool) (l : Nat) (f : Nat → Nat → Nat → E2) :=
  let start := if top then 0 else 1
  let states := ∑ m ∈ range (6-start), ∑ i ∈ range 3712,
    f (m+start) i (2560*(25*m+l)+min i 2559)
  let carry :=
    (∑ i ∈ range 2037, f 0 (1+i) (2560*(125+l)+i)) +
    (∑ i ∈ range 31, f 0 (2438+i) (2560*(125+l)+2437+i))
  let input :=
    (∑ i ∈ range (if l < 14 then 2038 else 2037), f 0 i (950272+17*i+l)) +
    (∑ i ∈ range 449, f 0 (2038+i) (1015868+512*l+i))
  states + if top then 0 else carry + if l < 17 then input else 0

theorem laneDecoded_eq (r : Result) (top : Bool) (k : Fin 32) (l : Nat)
    (len : (choose r top).point.length = 15) (hl : l < 25) :
    laneValue z (side ((endpoints r).read k.val) top) top l =
      laneDecoded top l (laneAt z (choose r top) k l) := by
  have h := laneAt_eq z r top k l len hl
  dsimp only [laneValue,laneDecoded]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun m hm => sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hm hi
    exact h _ _ _ (by omega) (by omega)
  split
  · rfl
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i hi => h 0 _ _ (by decide) ?_ <;>
      simp only [mem_range] at hi <;> omega
  split
  · have hh : (if l < 14 then 2038 else 2037 : Nat) < 4096 := by split <;> decide
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i hi => h 0 _ _ (by decide) ?_ <;>
      simp only [mem_range] at hi <;> omega
  · rfl

def parentDecoded (c : KClaimF) (k : Fin 32) :=
  eqAtF (c.dec.point.map (invFrobE2 k.val)) 2487 *
    ∑ j ∈ range 8, ∑ b ∈ range 2, Packed674.Shared.PrivateGrid.limbCoeff c.dec j b k *
      ofK2 (Bridge.unpack z (2*(2560*(125+j%4)+(2485+j/4))+b))

theorem parentDecoded_eq (r : Result) (k : Fin 32) (len : r.core.sp.1.point.length = 15) :
    parentValue z ((endpoints r).read k.val) = parentDecoded z r.core.sp.1 k := by
  rw [parentValue,parentDecoded,← FE2.fe2_mul_eq,parent_factor r k len,eqAtFB_eq,
    toE2_eqAtF,point_map]
  exact congrArg (_ * ·) (sum_congr rfl fun j hj => parentWord_dec z r k j _ (mem_range.mp hj))

def layerDecoded (c : KClaimF) (top : Bool) (k : Fin 32) :=
  ∑ l ∈ range 25, laneDecoded top l (laneAt z c k l)

def partDecoded (r : Result) (k : Fin 32) :=
  (r.core.state.weights k).toE2 *
    (layerDecoded z r.core.sp.1 false k + parentDecoded z r.core.sp.1 k +
      invFrobE2 k.val r.core.μ.toE2 * layerDecoded z r.core.sp.2 true k)

theorem partDecoded_eq (r : Result) (k : Fin 32)
    (hb : r.core.sp.1.point.length = 15) (ht : r.core.sp.2.point.length = 15) :
    partValue z ((endpoints r).read k.val) = partDecoded z r k := by
  have sides (top : Bool) (len : (choose r top).point.length = 15) :
      (∑ l ∈ range 25, laneValue z (side ((endpoints r).read k.val) top) top l) =
        layerDecoded z (choose r top) top k :=
    sum_congr rfl fun l hl => laneDecoded_eq z r top k l len (mem_range.mp hl)
  have a := sides false hb
  have b := sides true ht
  simp only [side,choose,Bool.false_eq_true,↓reduceIte] at a b
  rw [partValue,partDecoded,a,b,parentDecoded_eq z r k hb,(scalars r k).1,
    (scalars r k).2,toE2_invFrobFE2]

end
end Trial.Entry.Capture.Sponge

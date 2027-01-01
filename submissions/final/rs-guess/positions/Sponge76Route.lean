import Sponge76
import FastProject76

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
open Trial.Entry.Bridge
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

theorem cache_eq (n : Nat) (f : Nat → FE2) : (cache n f).read = f := by
  funext i
  simp only [cache]
  split <;> simp [Array.getElem_ofFn]

theorem highPages_eq (f : Nat → FE2) : (highPages f).read = f := by
  funext j
  simp only [highPages]
  split
  · simp only [Array.getElem_ofFn,show 1250+(j-1250)=j by omega]
  · rfl

theorem highTable_eq (col top : Nat → FE2) (poly : Array FE2) (j : Nat) :
    (highTable col top poly).read j =
      m2B (col (j/194)) (m2B (top (j%2)) (poly.getD (j%194/2) 0)) := by
  simp only [highTable,fillHigh,highPages_eq,cache_eq,m2B_mul]
  rw [show (2*(j/194)+j%2)/2=j/194 by omega,show (2*(j/194)+j%2)%2=j%2 by omega,mul_assoc]

theorem table_eq (p : List FE2) : (table p).read = eqAtFB p := by
  funext i
  rw [table]
  split
  · dsimp only
    rw [eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (Nat.mod_lt _ (by positivity)),
      eqAtFB_eq,← eqAtF_mod]
  · rfl

theorem poweredDigit_eq (p : List FE2) (k : Fin 32) :
    (poweredDigit (digitPowers p) k).read = (table ((p.take 8).map (invFrobFE2 k.val))).read := by
  funext i
  have hm : i%256 < 256 := Nat.mod_lt _ (by decide)
  simp only [poweredDigit,digitPowers,powerRows_eq,Array.map_ofFn]
  simp only [Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn,dite_eq_left hm,Option.getD_some,Function.comp_apply,table_eq,eqAtFB_eq]
  have dvd : 2^(p.take 8).length ∣ 256 :=
    pow_dvd_pow 2 (show (p.take 8).length ≤ 8 by simp)
  have he : eqAtF (p.take 8) (i%256) = eqAtF (p.take 8) i := by
    rw [eqAtF_mod (p.take 8) (i%256),Nat.mod_mod_of_dvd _ dvd,← eqAtF_mod]
  rw [he]
  apply FE2.toE2_injective
  simp only [toE2_invFrobFE2,toE2_eqAtF,invFrobE2_eqAtF,List.map_map]
  congr 2
  exact funext fun x => (toE2_invFrobFE2 k.val x).symm

theorem poweredLower_eq (p : List FE2) (k : Fin 32) (col : LaneRow) :
    poweredLower (digitPowers p) k ((powerRows (p.take 12).toArray).getD k.val #[]).toList col =
    lowerRow ((powerRows (p.take 12).toArray).getD k.val #[]).toList col := by
  simp only [poweredLower,lowerRow,poweredDigit_eq,powerRows_eq,Array.toList_map,
    ← List.map_take,List.take_take,show min 8 12 = 8 by decide]

theorem joinedEndpoints_eq (r : Result) :
    joinedEndpoints r = endpointsWith upperRow r lowerRow := by
  simp only [joinedEndpoints,poweredLower_eq,endpointsWith,RowSpeed.parentRows_eq,lookupBank,fastRows,RowSpeed.upperRows]

section
open Finset
theorem tableTotal (p : List FE2) :
    ∑ i ∈ range (2 ^ p.length), eqAtF p i = 1 := by
  simpa only [← List.sum_toFinset (eqAtF p) List.nodup_range,List.toFinset_range] using eqSum_one p

theorem upperPadding_eq (x : List FE2) :
    upperPadding x = tailWeight (table (x.take 8)).read (table (x.drop 8)).read := by
  unfold upperPadding
  dsimp only
  split
  · rename_i h
    generalize x.take 8 = p at *
    have hl : (p.take 7).length = 7 := by simp [h]
    have full : ∑ i ∈ range 256, eqAtF p i = 1 := by
      simpa only [h,show 2^8=(256:Nat) by decide] using tableTotal p
    have half : ∑ i ∈ range 128, eqAtF p i = eqAtF (p.drop 7) 0 := by
      have hh : ∑ i ∈ range 128, eqAtF (p.take 7) i = 1 := by
        simpa only [hl,show 2^7=(128:Nat) by decide] using tableTotal (p.take 7)
      calc
        _ = ∑ i ∈ range 128, eqAtF (p.take 7) i * eqAtF (p.drop 7) 0 := by
          refine sum_congr rfl fun i hi => ?_
          have e := eqAtF_append (p.take 7) (p.drop 7) i
          rw [List.take_append_drop,hl,Nat.div_eq_of_lt (by exact mem_range.mp hi)] at e
          exact e
        _ = _ := by rw [← sum_mul,hh,one_mul]
    simp only [tailWeight,table_eq,sumRangeFE2_eq,eqAtFB_eq,full,half,m2B_mul,mul_one]
  · rfl

theorem upperLayer_eq (v : View) (x : List FE2) (c : LaneRow) :
    layer v (upperRow x c) true = layer v (row x c) true := by
  simp only [layer_spec,laneSum,laneState,stateWeightsBuilt,fillStateWeights,
    upperRow,row,upperPadding_eq,↓reduceIte]

theorem upperPart_eq (v : View) (r : Result) (k : Nat) :
    part v ((endpointsWith upperRow r).read k) = part v ((endpoints r).read k) := by
  simp only [part,endpoints,endpointsWith,Array.getElem_ofFn,upperLayer_eq]

end

-- All contributions use compact word indices rather than limb indices.
-- These lemmas tie them to the inverse map used during extraction.
theorem state_route (l r : Nat) (hl : l < 150) (hr : r < 2560) :
    Bridge.route ((2560*l+r)/2) = some (Bridge.slot ((2560*l+r)/2)) := by
  simp [Bridge.route,Bridge.rank,show (2560*l+r)/2 < 192000 by omega]

theorem stream_route (l r : Nat) (hl : l < 17) (h : 17*r+l < 34643) :
    Bridge.route ((950272+17*r+l)/2) = some (Bridge.slot ((538602+17*r+l)/2)) := by
  unfold Bridge.route Bridge.rank
  split_ifs <;> try omega
  simp only [Option.map_some,Option.some.injEq]
  apply congrArg Bridge.slot
  omega

theorem input_route (l r : Nat) (hl : l < 17) (hr : r < 449) :
    Bridge.route ((1015868+512*l+r)/2) = some (Bridge.slot ((573842+450*l+r)/2)) := by
  have div : ((1015868+512*l+r)/2-507934)/256 = l := by omega
  have rem : ((1015868+512*l+r)/2-507934)%256 = r/2 := by omega
  simp only [Bridge.route,Bridge.rank,div,rem]
  split_ifs <;> try omega
  simp only [Option.map_some,Option.some.injEq]
  apply congrArg Bridge.slot
  omega

theorem slot_parts (n : Nat) (h : n < 2*live) :
    Bridge.slot (n/2)%16 = n/256/194 ∧ Bridge.slot (n/2)/16%128 = n/2%128 ∧
    Bridge.slot (n/2)/2048%2 = n/256%2 ∧ Bridge.slot (n/2)/4096 = n/256%194/2 := by

  unfold live at h
  unfold Bridge.slot height at *
  have d : 16*(n/2%24832)+n/2/24832 = n/2/24832 + 16*(n/2%24832) := by omega
  have le : n/2/24832 < 16 := by omega
  rw [d,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt le]
  have dv : (n/2/24832 + 16*(n/2%24832))/16 = n/2%24832 := by
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 16),Nat.div_eq_of_lt le,Nat.zero_add]
  rw [show (2048:Nat)=16*128 by decide,show (4096:Nat)=16*256 by decide,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,dv]
  rw [show (24832:Nat)=128*194 by decide, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
  simp only [Nat.div_div_eq_div_mul]
  refine ⟨trivial,trivial,Nat.mod_mul_right_mod _ 2 97,?_⟩
  rw [show (256:Nat)=128*2 by decide, ← Nat.div_div_eq_div_mul (n/2%(128*194)) 128 2, Nat.mod_mul_right_div_self]
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 128]

def limb (v : View) (n b : Nat) :=
  (if b = 0 then v.d0 else v.d1) * (v.low n * v.high (n/256))

theorem low_periodic (eq : Equation) (t n : Nat) (len : eq.alphas.size = 12) :
    (make eq t).low n = (make eq t).low (n%256) := by
  simp only [make,table_eq,eqAtFB_eq]
  refine (eqAtF_mod _ n).trans ?_
  rw [show (FaceTwist.applyTwist t dualCoordinates.2.1 ::
    ((eq.alphas.toList.map (FaceTwist.applyTwist t)).drop 4).take 7).length = 8 by
      simp [len]]
  rfl

theorem split_kernel (ws : List FE2) (len : ws.length = 12) (n : Nat) (h : n < 2*live) :
    eqAtFB ws (Bridge.slot (n/2)) =
      eqAtFB (ws.take 4) (n/256/194) *
        (eqAtFB ((ws.drop 4).take 7) (n/2) * eqAtFB (ws.drop 11) (n/256%2)) := by
  obtain ⟨col,digit,top,_⟩ := slot_parts n h
  have mod_eq (p : List FE2) (x y : Nat) (he : x%2^p.length = y%2^p.length) :
      eqAtF p x = eqAtF p y := by rw [eqAtF_mod p x,he,← eqAtF_mod]
  have hw : (ws.take 4).length = 4 := by simp [len]
  have hd : ((ws.drop 4).take 7).length = 7 := by simp [len]
  have ht : (ws.drop 11).length = 1 := by simp [len]
  have s := eqAtF_append (ws.take 4) (ws.drop 4) (Bridge.slot (n/2))
  rw [List.take_append_drop,hw] at s
  have r := eqAtF_append ((ws.drop 4).take 7) ((ws.drop 4).drop 7) (Bridge.slot (n/2)/16)
  rw [List.take_append_drop,hd,List.drop_drop] at r
  simp only [eqAtFB_eq]
  rw [s,show 2^4 = (16:Nat) by decide,r]
  rw [mod_eq (ws.take 4) (Bridge.slot (n/2)) (n/256/194) (by rw [hw]; omega),
    mod_eq ((ws.drop 4).take 7) (Bridge.slot (n/2)/16) (n/2) (by rw [hd]; omega),
    mod_eq (ws.drop 11) (Bridge.slot (n/2)/16/2^7) (n/256%2) (by rw [ht,Nat.div_div_eq_div_mul]; norm_num; rw [top])]

theorem limb_eq (eq : Equation) (t n b : Nat)
    (len : eq.alphas.size = 12) (h : n < 2*live) (hb : b < 2) :
    limb (make eq t) n b =
      eqAtFB ([dualCoordinates.1,dualCoordinates.2.1].map (twist t)) (2*n+b) *
      (eqAtFB (eq.alphas.toList.map (twist t)) (Bridge.slot (n/2)) *
        (eq.poly.map (twist t)).getD (Bridge.slot (n/2)/4096) 0) := by
  have hl : (eq.alphas.toList.map (twist t)).length = 12 := by simp [len]
  obtain ⟨_,_,_,band⟩ := slot_parts n h
  simp only [limb,make,highTable_eq,table_eq,FaceTwist.applyTwist_eq,m2B_mul,
    split_kernel _ hl n h,band,List.map_cons,List.map_nil,eqAtFB_eq,eqAtF_succ,
    show (2*n+b)/2 = n by omega,eqAtF_nil,mul_one]
  have br : (2*n+b)%2=b := by omega
  rw [br]
  interval_cases b <;> simp only [Nat.zero_ne_one,↓reduceIte,Nat.one_ne_zero] <;> ring

theorem limb_bank (eq : Equation) (t n word b : Nat)
    (len : eq.alphas.size = 12) (h : n < 2*live) (hb : b < 2)
    (parity : n%2 = word%2) (hr : Bridge.route (word/2) = some (Bridge.slot (n/2))) :
    limb (make eq t) n b = (Bridge.bank eq t).read (2*word+b) := by
  have size : ([dualCoordinates.1,dualCoordinates.2.1].map (twist t)).length = 2 := by simp
  rw [limb_eq eq t n b len h hb]
  simp only [Bridge.bank,pair_lo,pair_hi,show (2*word+b)/4 = word/2 by omega,hr,m2B_mul,eqAtFB_eq]
  rw [eqAtF_mod _ (2*n+b),size,show (2*n+b)%2^2 = (2*word+b)%4 by omega]

end Trial.Entry.Capture.Sponge

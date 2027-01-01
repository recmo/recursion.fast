import LinkFold76
import Reader76
import OpeningTrace76Front
import Sponge76Projection
import Physical76

namespace Trial.Entry.Capture.Tile
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
open Trial.Entry.Bridge
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192

theorem digit_page (u : Split) (w j i : Nat) (h : i < w) :
    atIndex u w (i+w*j) = u.digit i * u.page j := by
  rw [atIndex,m2B_mul,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,
      Nat.add_mul_div_left _ _ (by omega : 0 < w),Nat.div_eq_of_lt h,Nat.zero_add]

theorem rect_eq (u v : Split) (w d pages m : Nat) (hw : 0 < w) (hm : w ≤ m) :
    rect u v (prepareGather w u.digit) (prepareGather m v.digit) w d pages =
      ∑ i ∈ range (w*pages), atIndex u w i * atIndex v w (d+i) := by
  have hoff := Nat.mod_lt d hw
  have hd := Nat.mod_add_div d w
  rw [sum_range_mulW]
  dsimp only [rect]
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
  simp only [m2B_mul,sumRangeFE2_eq,Nat.zero_add]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => lhs; arg 1; rw [show w = (w-d%w)+d%w by omega]
  rw [sum_range_add,mul_add,sum_mul,sum_mul,mul_sum,mul_sum]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [digit_page u w j i (by omega),show d+(i+w*j)=d%w+i+w*(d/w+j) by
      rw [Nat.mul_add]; omega,digit_page v w _ _ (by omega)]
    ac_rfl
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [digit_page u w j _ (by omega),show d+(w-d%w+i+w*j)=i+w*(d/w+j+1) by
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]; omega,digit_page v w _ _ (by omega)]
    ac_rfl

set_option maxHeartbeats 550000 in
theorem segment_eq (u : Split) (v : Sponge.View) (s d n : Nat)
    (hp : ∀ i, v.low i = v.low (i%256))
    (hv : v.mirror = prepareGather 512 v.low) :
    segment (scalarRow u) v s d n =
      ∑ i ∈ range n, atIndex u 256 (s+i) * atIndex ⟨v.low,v.high⟩ 256 (d+i) := by
  have run (a b k : Nat) (hk : a%256+k ≤ 256) :
      Sponge.shifted v (scalarRow u) a b k =
      ∑ i ∈ range k, atIndex u 256 (a+i) * atIndex ⟨v.low,v.high⟩ 256 (b+i) := by
    rw [Sponge.shifted_eq v _ hp hv rfl _ _ _ hk]
    simp only [Sponge.src,Sponge.dst,atIndex,m2B_mul,scalarRow]
  let a := min n ((256-s%256)%256)
  let m := (n-a)/256
  have ha : a ≤ n := min_le_left _ _
  have hm : a + 256*m ≤ n := by unfold m; omega
  conv_rhs => lhs; arg 1; rw [show n = a+256*m+(n-(a+256*m)) by omega]
  rw [sum_range_add,sum_range_add]
  simp only [segment,Nat.mul_comm _ 256]
  rw [run s d a (by unfold a; omega),
    run (s+(a+256*m)) (d+(a+256*m)) (n-(a+256*m)) (by unfold m a; omega)]
  apply congrArg₂ (· + ·)
  congr 1
  by_cases h : m = 0
  · simp [show (n-min n ((256-s%256)%256))/256 = 0 from h,h]
  · have align : (s+a)%256 = 0 := by unfold m a at *; omega
    dsimp only [scalarRow]
    rw [ite_eq_right h,hv,rect_eq _ ⟨v.low,v.high⟩ 256 _ _ 512 (by decide) (by decide)]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.add_assoc d,← Nat.add_assoc s]
    simp only [atIndex,Nat.add_mod (s+a) i,align,Nat.zero_add,Nat.mod_mod,
      show (s+a+i)/256=(s+a)/256+i/256 by omega]
    rfl
  simp only [Nat.add_assoc]

theorem point_eq (x : List FE2) (b : Nat) (h : b ≤ x.length) (i : Nat) :
    atIndex (splitPoint b x) (2^b) i = eqAtFB x i := by
  have hw : (x.take b).length = b := by simp [h]
  have hs := eqAtF_append (x.take b) (x.drop b) i
  rw [List.take_append_drop,eqAtF_mod (x.take b),hw] at hs
  simp only [atIndex,splitPoint,Bridge.lookup_eq,m2B_mul,eqAtFB_eq]
  exact hs.symm

theorem spans_sum (f : Nat → FE2) (x : List FE2) (ss : List Span) :
    aggregate f (ss.flatMap (termsAt (source x).read)) =
      (ss.map fun s => aggregate f (termsAt (source x).read s)).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [List.flatMap_cons,Sponge.aggregate_append,ih,List.map_cons,List.sum_cons]

set_option maxHeartbeats 550000
theorem scale_sum (a : FE2) (l : List FE2) : a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.sum_cons,List.map_cons,mul_add,ih]

theorem read_rebase (x : List FE2) (s : Nat) (hs : s%256 = 60) (i : Nat) :
    let u := scalarRow (splitPoint 8 x)
    Sponge.read16 (rebase (scalarGroups x u) s) (2048+i) = Sponge.src u (s+4+i) := by
  let u := scalarRow (splitPoint 8 x)
  have he : Sponge.read16 (rebase (scalarGroups x u) s) (2048+i) =
      Sponge.read16 (scalarGroups x u) (s+4+i) := by
    simp only [Sponge.read16,rebase,
      show (2048+i)%16 = (s+4+i)%16 by omega,
      show (s+4)/16+((2048+i)/16-128) = (s+4+i)/16 by omega]
  dsimp only
  rw [he,scalarGroups,Sponge.read16_eq]
  simp only [Sponge.src,u,scalarRow,splitPoint,Bridge.lookup_eq]

set_option maxHeartbeats 850000 in
theorem shortSegment_eq (eq : Equation) (t : Nat) (x : List FE2) (len : eq.alphas.size = 12)
    (s d n : Nat) :
    let u := scalarRow (splitPoint 8 x)
    let v := Sponge.make eq t
    shortSegment u (scalarGroups x u) v s d n = segment u v s d n := by
  let u := scalarRow (splitPoint 8 x)
  let v := Sponge.make eq t
  dsimp only [shortSegment]
  split
  · next h =>
      have hp := fun i => Sponge.low_periodic eq t i len
      have hm := Sponge.aligned_eq (rebase (scalarGroups x u) s) v.input rfl rfl rfl rfl
        (d+4) h.2.2.1 h.2.2.2
      simp only [read_rebase x s h.2.1,Sponge.dest16,u,v] at hm
      rw [segment_eq _ _ _ _ _ hp rfl,
        Sponge.shifted_eq _ _ hp rfl rfl _ _ _ (by omega),hm,
        Sponge.shifted_eq _ _ hp rfl rfl _ _ _ (by omega)]
      conv_rhs => lhs; arg 1; rw [show n = 4+432+13 by omega]
      rw [sum_range_add,sum_range_add]
      simp only [Sponge.src,Sponge.dst,scalarRow,atIndex,m2B_mul,show (436:Nat)=4+432 by decide,Nat.add_assoc]
  · rfl

theorem scalars_eq (eq : Equation) (t : Nat) (x : List FE2) (hx : 8 ≤ x.length)
    (len : eq.alphas.size = 12) (ok : regular = true) :
    scalars (scalarRow (splitPoint 8 x)) (scalarGroups x (scalarRow (splitPoint 8 x))) (Sponge.make eq t) =
      aggregate (Bridge.bank eq t).read (typedTerms x) := by
  rw [typedTerms,spans_sum,scalars,m2B_mul,scale_sum]
  apply congrArg List.sum
  rw [List.map_map]
  apply List.map_congr_left
  intro s hs
  have good := List.all_eq_true.mp ok s hs
  dsimp only [Function.comp_def]
  rw [shortSegment_eq eq t x len,segment_eq _ _ _ _ _ (fun i => Sponge.low_periodic eq t i len) rfl,mul_sum,termsAt,← Sponge.many,Sponge.aggregate_many]
  refine sum_congr rfl fun j hj => ?_
  have h := of_decide_eq_true (List.all_eq_true.mp good j (List.mem_range.mpr (mem_range.mp hj)))
  rw [show (256:Nat) = 2^8 by decide,point_eq _ _ hx,source_eq,wordTerms,← Sponge.emit,
    Sponge.emit_eq eq t (start s+j) _ _ _ len h.1 h.2.1 h.2.2]
  simp only [atIndex,m2B_mul,Sponge.mix,Sponge.dst]
  ring

theorem plane_bank (eq : Equation) (t i : Nat) (len : eq.alphas.size = 12) (hi : i < 16384) :
    let v := Sponge.make eq t
    atIndex ⟨fun j => (if j%2 = 0 then v.d0 else v.d1) * (v.low (j/2)),v.high⟩
      512 (4*290746+i) = (Bridge.bank eq t).read (planeStart+i) := by
  let n := 2*290746+i/2
  have route : Bridge.route ((planeStart/2+i/2)/2) = some (Bridge.slot (n/2)) := by
    rw [show (planeStart/2+i/2)/2 = (planeStart+i)/4 by unfold planeStart; omega,
      plane_route hi,show n/2=290746+i/4 by unfold n;omega]
  have h := Sponge.limb_bank eq t n (planeStart/2+i/2) (i%2) len
    (by unfold n live;omega) (by omega) (by unfold n planeStart;omega) route
  rw [show 2*(planeStart/2+i/2)+i%2 = planeStart+i by unfold planeStart;omega] at h
  dsimp only
  simp only [← h,Sponge.limb,atIndex,m2B_mul,Sponge.low_periodic eq t n len]
  rw [show (4*290746+i)%512%2=i%2 by omega,show (4*290746+i)%512/2=n%256 by unfold n;omega,
     show (4*290746+i)/512=n/256 by unfold n;omega,mul_assoc]

theorem plane_sum (f : Nat → FE2) (g : Nat → FE2) (n : Nat) :
    aggregate f ((List.range n).map fun i => (planeStart+i,g i)) =
      ∑ i ∈ range n, g i * f (planeStart+i) := by
  induction n with
  | zero => simp [aggregate]
  | succ n ih =>
    rw [List.range_succ,List.map_append,Sponge.aggregate_append,ih,sum_range_succ]
    simp only [List.map_cons,List.map_nil,aggregate_cons,show aggregate f [] = 0 by rfl,add_zero]

set_option maxHeartbeats 850000 in
theorem planeBlock (v : Sponge.View) (a : List FE2) (ha : 9 ≤ a.length)
    (hd : v.d0 = 1+v.d1) (hl : v.low = eqAtFB v.stateLow)
    (j : Nat) :
    let b := v.d1 :: v.stateLow
    digitPair 3 a b *
      (atIndex (splitPoint 6 (a.drop 3)) 64 j *
       atIndex ⟨(Sponge.table (b.drop 3)).read,v.high⟩ 64 (145373+j)) =
    ∑ i ∈ range 8, eqAtFB a (i+8*j) *
      atIndex ⟨fun z => (if z%2 = 0 then v.d0 else v.d1) * (v.low (z/2)),v.high⟩
        512 (4*290746+(i+8*j)) := by
  let b := v.d1 :: v.stateLow
  have hw : 6 ≤ (a.drop 3).length := by simp; omega
  have h := Placement.lowPair_eq id (fun _ _ => rfl) 3 j ((145373+j)%64) a b
  simp only [id_eq,show (2:Nat)^3=8 by decide] at h
  dsimp only
  rw [digitPair_eq,show (64:Nat) = 2^6 by decide,point_eq _ _ hw]
  simp only [atIndex,m2B_mul,Sponge.table_eq,eqAtFB_eq,← mul_assoc,show (2:Nat)^6=64 by decide]
  rw [← mul_assoc] at h
  rw [← h,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  let n := 4*290746+(i+8*j)
  have he : n%512 = i+8*((145373+j)%64) := by unfold n;omega
  have hm : n/512 = (145373+j)/64 := by unfold n;omega
  rw [he,hm,hl,eqAtFB_eq,show b = v.d1 :: v.stateLow by rfl,eqAtF_succ,hd]
  by_cases e : (i+8*((145373+j)%64))%2 = 1
  · rw [ite_eq_left e,ite_eq_right (by omega : ¬(i+8*((145373+j)%64))%2 = 0)]
    ac_rfl
  · rw [ite_eq_right e,ite_eq_left (by omega : (i+8*((145373+j)%64))%2 = 0)]
    ac_rfl

set_option maxHeartbeats 850000 in
theorem planeRect_eq (u v : Split) :
    planeRect (prepareGather 64 u.digit) (prepareGather 64 v.digit)
      (prepareGather 32 u.page) (prepareGather 33 fun i => v.page (145373/64+i)) =
    rect u v (prepareGather 64 u.digit) (prepareGather 64 v.digit) 64 145373 32 := by
  dsimp only [planeRect,rect]
  rw [gather_sum 32 33 _ _ 0 0 32 (by decide) (by decide),
      gather_sum 32 33 _ _ 0 1 32 (by decide) (by decide)]
  simp only [sumRangeFE2_eq,m2B_mul,mul_sum,← sum_add_distrib,Nat.zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [show 145373/64+(1+i) = 145373/64+i+1 by omega]
  ring

set_option maxHeartbeats 550000 in
theorem bitPlanes_eq (eq : Equation) (t : Nat) (r : Result) (hx : 9 ≤ r.core.wire.ry.length)
    (len : eq.alphas.size = 12) :
    bitPlanes (rows r) (planeDigits (rows r)).read (Sponge.make eq t) =
      aggregate (Bridge.bank eq t).read (planeTerms r) := by
  simp only [bitPlanes,planeDigits,Array.getElem_ofFn]
  rw [planeTerms_eq,plane_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hw : 9 ≤ ((r.core.wire.ry.take 14).map (invFrobFE2 k.val)).length := by simp [hx]
  have low : (Sponge.make eq t).low = eqAtFB (Sponge.make eq t).stateLow := by
    simp only [Sponge.make,Sponge.table_eq]
  let v := Sponge.make eq t
  let dst : Split := ⟨(Sponge.table ((v.d1 :: v.stateLow).drop 3)).read,v.high⟩
  rw [planeRect_eq ((rows r).getD k.val (0,[],⟨fun _ => 0,fun _ => 0⟩)).2.2 dst]
  simp only [m2B_mul,rect_eq _ _ _ _ _ 64 (by decide : 0 < 64) (by decide)]
  generalize he : (rows r).getD k.val (0,[],⟨fun _ => 0,fun _ => 0⟩) = u
  rw [Array.getD_eq_getD_getElem?,rows,Array.getElem?_ofFn,dite_eq_left k.isLt] at he
  rw [← he]
  simp only [
    Option.getD_some,powerRows_eq,Array.map_ofFn,Function.comp_def,planeWeight_eq,Array.toList_map,
    m2B_mul,planeFactor]
  conv_rhs => rw [show (16384:Nat) = 8*(64*32) by decide,sum_range_mulW]
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [mul_assoc,planeBlock _ _ hw rfl low,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [plane_bank _ _ _ len (by omega)]
  simp only [mul_assoc]

theorem linkBank_eq (eq : Equation) (t : Nat) (len : eq.alphas.size = 12) :
    linkBank (Sponge.make eq t) = (Bridge.bank eq t).read := by
  funext n
  unfold linkBank
  cases h : Bridge.rank (n/4) with
  | none => simp [Bridge.bank,Bridge.route,h]
  | some i =>
    have hi := (Bridge.physical_rank h).1
    let j := 2*i+n/2%2
    have hr : Bridge.route ((n/2)/2) = some (Bridge.slot (j/2)) := by
      rw [show (n/2)/2=n/4 by omega,Bridge.route,h,show j/2=i by unfold j;omega]
      rfl
    have hx := Sponge.limb_bank eq t j (n/2) (n%2) len (by unfold j;omega)
      (by omega) (by unfold j;omega) hr
    rw [show 2*(n/2)+n%2=n by omega] at hx
    simp only [m2B_mul]
    exact hx

open Lvm6.Balanced
attribute [local irreducible] blocks
set_option maxHeartbeats 850000
set_option maxRecDepth 30000

def unpackPairs (ts : PairBatch) :=
  ts.toList.foldl (fun out t => emitPair out t.1 t.2) #[]

theorem unpack_push (ts : PairBatch) (a : Nat) (w : FE2) :
    unpackPairs (ts.push (a,w)) = emitPair (unpackPairs ts) a w := by
  simp only [unpackPairs,Array.toList_push,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem unpack_pack (b : LinkFold.B) (cs : Array FE2) (scale : FE2)
    (ts : PairBatch) (ms : List Nat) :
    unpackPairs (packPairs b cs scale ts ms) =
      LinkFold.appendPairs b cs scale (unpackPairs ts) ms := by
  induction ms generalizing ts with
  | nil => rfl
  | cons m ms ih =>
    change unpackPairs (packPairs b cs scale (ts.push (moved76 b.addr[m]!,m2B scale cs[m]!)) ms) = _
    rw [ih,unpack_push,m2B_mul]
    rfl

theorem unpack_steps (l : Link) (rho : FE2) (ts : PairFrame) (bs : List LinkFold.B) :
    let s := bs.foldl (packStep l rho) ts
    (unpackPairs s.1,s.2) =
      bs.foldl (LinkFold.step l rho) (unpackPairs ts.1,ts.2) := by
  induction bs generalizing ts with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    dsimp only [packStep]
    rw [unpack_pack]
    rfl

theorem finish_eq (rho : FE2) (out : Array Bridge.Term) (s : Array Bridge.Term × FE2)
    (is : List Nat) :
    let t := is.foldl (packFinish rho) s
    (out ++ t.1,t.2) = is.foldl (LinkFold.finish rho) (out ++ s.1,s.2) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [packFinish,LinkFold.finish,emitWord,Array.append_push]

theorem unpack_link (l : Link) (rho : FE2) :
    linkTerms l rho = unpackPairs (packLink l rho).1 ++ (packLink l rho).2 := by
  rw [LinkFold.normalize]
  let s := blocks.toList.foldl (packStep l rho) (#[],1,rho)
  have he : (unpackPairs s.1,s.2) = LinkFold.frame l rho blocks.toList :=
    unpack_steps l rho (#[],1,rho) blocks.toList
  rw [← he]
  dsimp only [packLink]
  rw [unpack_push]
  have h := finish_eq rho (emitPair (unpackPairs s.1) (moved76 (accStart+88)) (rho*s.2.1))
    (#[],s.2.2) (List.range' 0 [:4].size)
  rw [Array.append_empty] at h
  exact (congrArg Prod.fst h).symm

theorem pair_weight (v : Sponge.View) (a : Nat) (hp : ∀ i, v.low i = v.low (i%256)) :
    pairWeight v (pairDigit v) a = wordWeight v a + yUnit * wordWeight v (a+1) := by
  unfold pairWeight
  dsimp only
  split
  · rename_i h
    have r (i : Nat) (lo : 393216 ≤ i) (hi : i < 547818) :
        wordWeight v i = v.low (i-9216) * v.high ((i-9216)/256) := by
      have hr : Bridge.rank (i/2) = some (192000+(i/2-196608)) := by
        rw [Bridge.rank,ite_eq_right (by omega),ite_eq_left (by omega)]
      simp only [wordWeight,hr,show 2*(192000+(i/2-196608))+i%2=i-9216 by omega,m2B_mul]
    rw [r a (by omega) (by omega),r (a+1) (by omega) (by omega),
      hp (a-9216),hp (a+1-9216),show (a+1-9216)%256=(a-9216)%256+1 by omega,
      show (a+1-9216)/256=(a-9216)/256 by omega]
    simp only [pairDigit,m2B_mul,add_mul,mul_assoc]
  · rw [m2B_mul]

theorem emit_word_value (v : Sponge.View) (ts : Array Bridge.Term) (a : Nat) (w : FE2) :
    aggregate (linkBank v) (emitWord ts a w).toList =
      aggregate (linkBank v) ts.toList +
        (v.d0 + FE2.ofK FK.x * v.d1) * (w * wordWeight v a) := by
  simp only [emitWord,Array.toList_push,Sponge.aggregate_append,aggregate_cons,
    show aggregate (linkBank v) [] = 0 by rfl,add_zero,linkBank,wordWeight,
    show 2*a/4=a/2 by omega,show (2*a+1)/4=a/2 by omega,
    show 2*a/2=a by omega,show (2*a+1)/2=a by omega,
    show 2*a%2=0 by omega,show (2*a+1)%2=1 by omega,↓reduceIte,Nat.one_ne_zero]
  cases h : Bridge.rank (a/2) <;> simp only [m2B_mul] <;> ring

theorem pair_induct {motive : PairBatch → Prop} (ts : PairBatch) (empty : motive #[])
    (push : ∀ ts t, motive ts → motive (ts.push t)) : motive ts := by
  obtain ⟨xs⟩ := ts
  induction xs using List.reverseRecOn with
  | nil => exact empty
  | append_singleton xs t ih =>
    rw [show (⟨xs ++ [t]⟩ : PairBatch) = (⟨xs⟩ : PairBatch).push t from
      Array.ext' (Array.toList_push (xs := (⟨xs⟩ : PairBatch)) (x := t)).symm]
    exact push ⟨xs⟩ t ih

theorem packed_sum (v : Sponge.View) (hp : ∀ i, v.low i = v.low (i%256)) (ts : PairBatch) :
    (v.d0 + FE2.ofK FK.x * v.d1) *
      ts.foldl (fun acc t => acc + t.2 * pairWeight v (pairDigit v) t.1) 0 =
      aggregate (linkBank v) (unpackPairs ts).toList := by
  induction ts using pair_induct with
  | empty => simp [unpackPairs,aggregate]
  | push ts t ih =>
    obtain ⟨a,w⟩ := t
    rw [Array.foldl_push,mul_add,ih,unpack_push,emitPair,emit_word_value,emit_word_value,
      pair_weight v a hp]
    ring

theorem packedLinkValue_eq (eq : Equation) (t : Nat) (len : eq.alphas.size = 12)
    (l : Link) (rho : FE2) :
    packedLinkValue (Sponge.make eq t) (packLink l rho) =
      aggregate (Bridge.bank eq t).read (linkTerms l rho).toList := by
  rw [unpack_link,Array.toList_append,Sponge.aggregate_append]
  simp only [packedLinkValue,Sponge.cache_eq,m2B_mul,
    packed_sum _ (fun i => Sponge.low_periodic eq t i len),linkBank_eq eq t len]

theorem sumFour_add (f g : Nat → FE2) (x y : FE2) :
    sumFour f x y + sumFour g x y = sumFour (fun k => f k + g k) x y := by
  apply FE2.toE2_injective
  simp only [FE2.toE2_add,sumFour_eq,mul_add,sum_add_distrib]

theorem lowerRow_eq : Sponge.lowerRow = Sponge.row := by
  funext x c
  simp only [Sponge.row,← Sponge.upperPadding_eq]
  rfl

theorem combined_eq (r : Result) (eq : Equation) :
    combined r eq = sponge r eq + Bridge.fastProject eq (physicalTerms r) := by
  unfold combined
  dsimp only
  split
  · rename_i h
    simp only [sponge,Sponge.joinedEndpoints_eq,lowerRow_eq,Sponge.edgePart_eq,Sponge.windowPart_eq eq _ h.1,Sponge.upperPart_eq,fastProject,physicalTerms,Sponge.aggregate_append,FaceTwist.applyTwist_eq,packedLinkValue_eq eq _ h.1,sumFour_add]
    refine congrArg (fun f => sumFour f eq.lambda dualCoordinates.2.2) (funext fun t => ?_)
    rw [scalars_eq _ _ _ (by have := h.2.1; omega) h.1 h.2.2,bitPlanes_eq _ _ _ h.2.1 h.1]
  · rfl
end Trial.Entry.Capture.Tile

namespace Trial.Entry.Capture
open RecursionFast Lvm Packed674
theorem projection_eq (r : Result) (eq : Equation) :
    projection r eq = withLink (fun x e => sponge x e + typed x e + planes x e) r eq := by
  simp only [projection,Tile.combined_eq,physicalTerms,withLink,typed,planes,Bridge.fastProject_eq,project_append,
    add_assoc]

end Trial.Entry.Capture

namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.Inner4Ary Packed674
open Trial.Entry.Opening
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

noncomputable def allTerms (r : Capture.Result) :=
  Capture.spongeTerms r ++ Capture.physicalTerms r

theorem projection_all (r : Capture.Result) (eq : Equation) (len : eq.alphas.size = 12) :
    Capture.projection r eq = Bridge.project eq (allTerms r) := by
  rw [Capture.projection,Capture.Tile.combined_eq,Capture.sponge_eq r eq len,Bridge.fastProject_eq,allTerms,
    Capture.project_append]

theorem stack_all (z : Idx → LeanVM.Parameters.E2) (r : Capture.Result) :
    BEEP.stackValue z (Bridge.placed (allTerms r)) =
      BEEP.stackValue z (Bridge.placed (Capture.spongeTerms r)) + Capture.physicalValue z r := by
  rw [allTerms,Capture.stack_append,Capture.stack_physical]

-- The full dispatch guard, exact signed-child schedule and adaptive
-- matrix all refer to the same recovered digest arrays.
theorem accepted {template : DynamicMatrix.Template} {vk stmt : Digest}
    {pi : Proof} {L : Log} (special : isS pi = true) (final : Cert.isB pi = true)
    (ok : (verify template vk stmt pi).runLog L = some true) :
    ∃ o p s f t r v d tag a b, Transport.decode (pi.extract 0 (pi.size-59)) = some o ∧
      Initial.recover stmt pi L = some (p,s) ∧
      Transcript.front vk stmt (pi.extract 0 (pi.size-59)) = some f ∧
      BEEP.Grid.Trace L f (Transcript.start s) t
        (Columns14.Internal.schedule.flatMap BEEP.Grid.atoms) ∧
      Unified.Terminal.Grid.Compact.CoefficientOk (DynamicMatrix.entries76 template p.left p.right)
        (DynamicMatrix.evaluate template p.left p.right) ∧
      Capture.shared (DynamicMatrix.evaluate template p.left p.right) f t.acc.reverse =
        some (r,[]) ∧ Capture.shape r ∧
      Opening.Trace.Run L (Capture.target stmt f r) (s.cap,s.samples)
        (initialCursor o t.st) v d a b ∧
      v.high.size = 1616 ∧ v.samples.size = 9 ∧ highBlock v.high 1552 = true ∧
      (∀ x ∈ v.samples, terminalCheck x (Columns14.Reader.tailPoly v.high) = true) ∧
      (digestBytes d.st ++ v.high,tag) ∈ L ∧ digestBytes tag = o.tag ∧
      (rows v d tag (fun e => e.alphas.size == 12 && e.poly.size == 128 &&
        Capture.projection r e == e.required)).runLog L = some true ∧
      BEEP.frontWeight (Bridge.placed (allTerms r))
        v.eq.lambda.toE2 (Opening.Trace.view a b v) = v.eq.required.toE2 := by
  rw [verify,V_S _ _ _ _ special,branches,dispatch,ite_eq_left final] at ok
  obtain ⟨o,p,s,f,t,r,v,d,tag,ho,hp,hf,tr,hr,good,hs,len,n,high,tests,mem,same,rows,sz,_,he⟩ :=
    Capture.accepted (m := DynamicMatrix.evaluate template) (proj := Capture.projection) ok
  obtain ⟨a,b,run⟩ := Opening.Trace.run (v:=v) (target:=Capture.target stmt f r)
    (initial:=(s.cap,s.samples)) (c:=initialCursor o t.st) hs
  refine ⟨o,p,s,f,t,r,v,d,tag,a,b,ho,hp,hf,tr,DynamicMatrix.evaluate_ok template p.left p.right,
    hr,good,run,len,n,high,tests,mem,same,rows,?_⟩
  rw [← he,projection_all r v.eq sz,run.front]

end Trial.Entry.Public

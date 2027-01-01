import Sponge76Carry

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem windows16_eq (u v w : Nat → FE2) (l : Nat) (hl : l ≤ 32) :
    (windows16 u (prepareGather 16 v) w).read l =
      ∑ i ∈ range 16, u i * v ((i+l)%16) * w (i+(i+l)/16) := by
  simp only [windows16]
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
  symm
  refine sum_bij (fun i _ => (i+l)%16) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro i hi j hj h
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  · intro j hj
    have := mem_range.mp hj
    refine ⟨(32-l+j)%16,mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    omega
  · intro i hi
    have := mem_range.mp hi
    have h₀ : (32-l+(i+l)%16)%16 = i := by omega
    have h₁ : 2-(32-l+(i+l)%16)/16 = (i+l)/16 := by omega
    simp only [h₀,h₁,Nat.zero_add,m2B_mul]
    ac_rfl

theorem digits16 (x : List FE2) (f : Nat → FE2) (base count i : Nat) (hi : i < 256) :
    let a := groups x f base count
    (table x).read i = a.digit (i%16) * a.middle (i/16) := by
  have h := read16_eq x (fun _ => 1) base count i
  simp only [read16,groups,fillGroups,table_eq,m2B_mul,mul_one,Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt (by omega : i/16 < 16)] at h
  simp only [groups,fillGroups,table_eq]
  exact h.symm

def streamSum (v : View) (r : Row) (l : Nat) :=
  let w := (cache 18 (fun q => dotGFArr r.pages v.streamHigh 0 (8*q) 8)).read
  let inner := windows16 r.input.middle v.input.middleDigits w
  let mid := cache 18 fun i => inner.read (14+i)
  (windows16 r.input.digit v.input.digits mid.read).read (10+l)

theorem msg_full (v : View) (r : Row)
    (hu : ∀ i < 256, r.digit i = r.input.digit (i%16) * r.input.middle (i/16))
    (hv : ∀ i < 256, v.low i = v.input.digit (i%16) * v.input.middle (i/16))
    (hd : v.input.digits = prepareGather 16 v.input.digit)
    (hm : v.input.middleDigits = prepareGather 16 v.input.middle)
    (hh : r.pages = prepareGather 16 r.page)
    (hs : v.streamHigh = prepareGather (18*8) (fun j => v.high (2103+j/8+17*(j%8))))
    (l : Nat) (hl : l < 17) :
    streamSum v r l = ∑ i ∈ range 2048, src r i * dst v (538602+17*i+l) := by
  have high (q : Nat) (hq : q < 18) :
      dotGFArr r.pages v.streamHigh 0 (8*q) 8 =
        ∑ j ∈ range 8, r.page j * v.high (2103+q+17*j) := by
    rw [hh,hs,gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    simp only [Nat.zero_add,show (8*q+j)/8=q by omega,show (8*q+j)%8=j by omega]
  simp only [streamSum,cache_eq,hd,hm]
  rw [windows16_eq _ _ _ _ (by omega)]
  conv_rhs =>
    rw [show (2048:Nat)=256*8 by decide,sum_range_mulW,sum_comm,
      show (256:Nat)=16*16 by decide,sum_range_mulW,sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have := mem_range.mp ha
  rw [windows16_eq _ _ _ _ (by omega),mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have := mem_range.mp hb
  rw [high _ (by omega),mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  let k := 538602+17*(a+16*b+16*16*j)+l
  let m := 14+(a+(a+(10+l))/16)
  have hk : k/256 = 2103+(b+(b+m)/16)+17*j := by unfold k m; omega
  have hn : k%256/16 = (b+m)%16 := by unfold k m; omega
  have ht : k%256%16 = (a+(10+l))%16 := by unfold k; omega
  rw [show (16:Nat)*16=256 by decide,src_tile _ _ _ (by omega),hu _ (by omega),
    show (a+16*b)%16=a by omega,show (a+16*b)/16=b by omega,
    dst,hk,hv _ (Nat.mod_lt _ (by decide)),hn,ht]
  unfold m
  ac_rfl

theorem msg_part (v : View) (r : Row)
    (hp : ∀ i, v.low i = v.low (i%256)) (l : Nat) (hl : l < 17) :
    let off := if l < 14 then 246 else 245
    r.page 7 * v.high (2103+17+17*7) *
      (∑ i ∈ range (256-off), r.digit (off+i) * v.low (234+17*(off+i)+l)) =
      ∑ i ∈ range (256-off), src r (1792+off+i) * dst v (538602+17*(1792+off+i)+l) := by
  dsimp only
  let off := if l < 14 then 246 else 245
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : i < 256-off := mem_range.mp hi
  have offval : off=246 ∨ off=245 := by unfold off; split <;> simp
  have dx : 538602+17*(1792+off+i)+l =
      (234+17*(off+i)+l)%256+256*(2103+17+17*7) := by omega
  rw [dx,dst_tile _ _ _ (Nat.mod_lt _ (by decide)),hp (234+17*(off+i)+l),
    show 1792+off+i = off+i+256*7 by omega,src_tile _ _ _ (by omega)]
  unfold off
  ac_rfl


theorem windowLoop_get (x : FE2) (a : Array FE2) (n step : Nat) (stop i j : USize)
    (hn : stop.toNat = n) (ha : a.size = n+step) (hs : a.size < 1073741824)
    (hi : i.toNat ≤ n) (hj : j.toNat = i.toNat+step)
    (out : Array FE2) (ho : out.size = i.toNat)
    (ok : ∀ k (hk : k < out.size), out[k] = a.getD k 0 + m2B x (a.getD k 0 + a.getD (k+step) 0))
    (k : Nat) (hk : k < n) :
    (windowLoop x a n step stop i j hn ha hs hi hj out ho).val.getD k 0 =
      a.getD k 0 + m2B x (a.getD k 0 + a.getD (k+step) 0) := by
  rw [windowLoop]
  split
  next lt =>
    have hl : i.toNat < stop.toNat := lt
    refine windowLoop_get _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ k hk
    intro t ht
    rw [Array.getElem_push]
    split
    · exact ok _ _
    next h =>
      have he : t = i.toNat := by rw [Array.size_push] at ht; omega
      subst t
      simp [Array.uget, Array.getD_eq_getD_getElem?, hj,
        show i.toNat < a.size by omega, show i.toNat+step < a.size by omega]
  next lt =>
    have hl : stop.toNat ≤ i.toNat := le_of_not_gt lt
    have hko : k < out.size := by omega
    simpa [Array.getD_eq_getD_getElem?, hko] using ok k hko
termination_by n-i.toNat
decreasing_by
  have il := usize_toNat_add_one i (by omega)
  omega

theorem windowStep_eq (x : FE2) (n step : Nat) (a : { a : Array FE2 // a.size = n+step }) :
    windowStep x n step a =
    ⟨Array.ofFn (fun j : Fin n =>
      let b := a.val[j.val]'(by rw [a.property]; omega)
      b + m2B x (b + a.val[j.val+step]'(by rw [a.property]; omega))), by simp⟩ := by
  unfold windowStep
  split
  · apply Subtype.ext
    apply Array.ext
    · rw [Array.size_ofFn]; exact (windowLoop ..).property
    intro k hk hk'
    have hkn : k < n := by simpa using hk'
    have ha := a.property
    have hw := windowLoop_get x a.val n step (USize.ofNat n) 0 (USize.ofNat step)
      (usize_toNat_ofNat_lt n (by omega)) ha (by assumption) (by simp)
      (by simpa using usize_toNat_ofNat_lt step (by omega))
      (Array.mkEmpty n) (by simp) (by simp) k hkn
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk] at hw
    simpa [Array.getD_eq_getD_getElem?, show k < a.val.size by omega,
      show k+step < a.val.size by omega] using hw
  · rfl

theorem compactWindows_eq (f : Nat → FE2) (p : List FE2) (n step i : Nat) (h : i < n) :
    (compactWindows f p n step).val[i]'(by rw [(compactWindows f p n step).property]; exact h) =
      (foldWindows f p n step).read i := by
  induction p generalizing n step i with
  | nil => simp [compactWindows,foldWindows,cache_eq]
  | cons x xs ih =>
    simp only [compactWindows,windowStep_eq,Array.getElem_ofFn,foldWindows,mixWindows,cache_eq]
    rw [ih _ _ i (by omega),ih _ _ (i+step) (by omega)]

theorem fastWindows_eq (f : Nat → FE2) (p : List FE2) (n step i : Nat) :
    (fastWindows f p n step).read i = (foldWindows f p n step).read i := by
  simp only [fastWindows,windowReader]
  split
  · exact compactWindows_eq _ _ _ _ _ ‹_›
  · rfl

theorem foldWindows_eq (f : Nat → FE2) (p : List FE2) (n step i : Nat) :
    (foldWindows f p n step).read i =
      ∑ j ∈ range (2^p.length), f (i+step*j) * eqAtF p j := by
  induction p generalizing n step i with
  | nil => simp [foldWindows,cache_eq,eqAtF]
  | cons x xs ih =>
    rw [foldWindows,mixWindows,cache_eq]
    simp only [ih,m2B_mul,List.length_cons,pow_succ',sum_range_mulW 2,
      ← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [sum_range_succ,range_zero,sum_empty,zero_add,eqAtF,
      show (2*j)%2=0 by omega,show (1+2*j)%2=1 by omega,
      show (2*j)/2=j by omega,show (1+2*j)/2=j by omega,
      ↓reduceIte,Nat.zero_ne_one]
    rw [show i+step*(2*j)=i+2*step*j by ring,
        show i+step*(1+2*j)=i+step+2*step*j by ring]
    ring

theorem pageSource_eq (u : Groups) (hu : u.pages = prepareGather 27 (fun j => u.page (128+j))) (i : Nat) :
    pageSource u i = if 15 ≤ i ∧ i < 42 then u.page (128+(i-15)) else 0 := by
  unfold pageSource
  split
  · rw [hu,prepareGather_eq_ofFn,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
      dif_pos (by omega : i-15 < 27)]
    rfl
  · rfl

theorem pageWindow_eq (u : Groups) (p : List FE2) (hp : p.length = 4)
    (hu : u.pages = prepareGather 27 (fun j => u.page (128+j)))
    (j a b k : Nat) (ha : a+k ≤ 27) (hb : b+k ≤ 16)
    (start : j+b = 15+a)
    (support : ∀ i < 16, 15 ≤ j+i → j+i < 42 → b ≤ i ∧ i < b+k) :
    (fastWindows (pageSource u) p 42 1).read j =
      dotGFArr u.pages (prepareGather 16 (table p).read) a b k := by
  rw [fastWindows_eq,foldWindows_eq,hp,hu,gather_sum _ _ _ _ _ _ _ ha hb]
  simp only [one_mul,show (2:Nat)^4=16 by decide,table_eq,eqAtFB_eq]
  let s := (range k).image (fun i => b+i)
  have incl : s ⊆ range 16 := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    simp only [mem_range] at *
    omega
  rw [← sum_subset incl]
  · unfold s
    rw [sum_image (by intro x _ y _ h; dsimp at h; omega : Set.InjOn (fun i => b+i) (range k))]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [pageSource_eq u hu,ite_eq_left (by omega : 15 ≤ j+(b+i) ∧ j+(b+i) < 42),
      show j+(b+i)-15 = a+i by omega]
  · intro i hi ne
    have hz : ¬ (15 ≤ j+i ∧ j+i < 42) := by
      intro h
      have hh := support i (mem_range.mp hi) h.1 h.2
      exact ne (mem_image.mpr ⟨i-b,mem_range.mpr (by omega),by omega⟩)
    simp [pageSource_eq u hu,hz]

theorem windowBank_eq (u v : Groups) (p : List FE2) (hp : p.length = 4)
    (hu : u.pages = prepareGather 27 (fun j => u.page (128+j)))
    (hv : v.middleDigits = prepareGather 16 (table p).read) :
    windowBank u p = pageBank u v := by
  apply Array.ext
  · simp [windowBank,collectPages,pageBank]
  · intro i hi _
    have h : i < 16 := by simpa [windowBank,collectPages] using hi
    simp only [windowBank,collectPages,pageBank,Array.getElem_ofFn,pageSums,hv]
    let n := 16-i
    let m := min 16 (27-n)
    have w := pageWindow_eq u p hp hu
    rw [w (15-i) 0 i n (by unfold n; omega) (by unfold n; omega) (by omega)
          (by unfold n; intros; omega),
        w (31-i) n 0 m (by unfold m n; omega) (by unfold m n; omega) (by unfold n; omega)
          (by unfold m n; intros; omega)]
    split
    · have z : 27-(n+m) = 0 := by unfold m n; omega
      rw [z,dotGFArr_eq _ _ (n+m) 0 0,sumU_eq]
      simp [m,n]
    · rw [w (47-i) (n+m) 0 (27-(n+m)) (by unfold m n; omega)
          (by unfold m n; omega) (by unfold m n; omega) (by unfold m n; intros; omega)]

theorem windowPart_eq (eq : Equation) (t : Nat) (len : eq.alphas.size = 12)
    (r : Result) (k : Nat) :
    windowPart (make eq t) ((endpointsWith upperRow r).read k) =
      part (make eq t) ((endpointsWith upperRow r).read k) := by
  let v := make eq t
  let e := (endpointsWith upperRow r).read k
  have w := windowBank_eq e.bottom.input v.input (v.stateLow.drop 4)
    (by simp [v,make,len]) (by simp only [e,endpointsWith,Array.getElem_ofFn]; rfl) rfl
  change windowPart v e = part v e
  unfold windowPart
  dsimp only
  rw [w]
  rfl

theorem edgePair (r : Row) (v : View) (x y : FE2) (xs ys : List FE2)
    (hr : r.digit = eqAtFB (x::xs)) (hv : v.low = eqAtFB (y::ys)) (i j : Nat) :
    r.digit (2*i) * v.low (2*j) + r.digit (2*i+1) * v.low (2*j+1) =
    (1+x+y) * (pairWeight r i * eqAtFB ys j) := by
  simp only [pairWeight,hr,hv,eqAtFB_eq,eqAtF,
    show (2*i)%2=0 by omega, show (2*j)%2=0 by omega,
    show (2*i+1)%2=1 by omega, show (2*j+1)%2=1 by omega,
    show 2*i/2=i by omega, show 2*j/2=j by omega,
    show (2*i+1)/2=i by omega, show (2*j+1)/2=j by omega,
    ↓reduceIte,Nat.zero_ne_one]
  have h (a : FE2) : (1+x)*a+x*a=a := by
    rw [add_mul,one_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [h]
  calc
    _ = (1+x+y) * (eqAtF xs i * eqAtF ys j) +
      (x*y*(eqAtF xs i * eqAtF ys j)+x*y*(eqAtF xs i * eqAtF ys j)) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

theorem edgeGather (r : Row) (v : View) (x y : FE2) (xs ys : List FE2)
    (hr : r.digit = eqAtFB (x::xs)) (hv : v.low = eqAtFB (y::ys))
    (ht : v.stateLow.tail = ys) (a b n : Nat) (hb : b+n ≤ 128) :
    (1+x+y) * dotGFArr (prepareGather n (fun i => pairWeight r (a+i))) (lowPairs v) 0 b n =
      ∑ i ∈ range (2*n), r.digit (2*a+i) * v.low (2*b+i) := by
  rw [lowPairs,gather_sum _ _ _ _ _ _ _ (by omega) hb,table_eq,ht,mul_sum,sum_range_mulW]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,add_zero,← Nat.add_assoc,
    show 2*a+1+2*i=2*(a+i)+1 by omega,show 2*b+1+2*i=2*(b+i)+1 by omega,
    show 2*a+2*i=2*(a+i) by omega,show 2*b+2*i=2*(b+i) by omega]
  exact (edgePair r v x y xs ys hr hv (a+i) (b+i)).symm

theorem scaleEdge (f g : Nat → FE2) (c : FE2) (b n : Nat) (hb : b+n ≤ 128) :
    dotGFArr (prepareGather n fun i => m2B c (f i)) (prepareGather 128 g) 0 b n =
      c * dotGFArr (prepareGather n f) (prepareGather 128 g) 0 b n := by
  rw [gather_sum _ _ _ _ _ _ _ (by omega) hb,gather_sum _ _ _ _ _ _ _ (by omega) hb,mul_sum]
  simp only [m2B_mul,mul_assoc]

theorem extendEdge (f g : Nat → FE2) (c last : FE2) (b : Nat) (hb : b+4 ≤ 128) :
    dotGFArr (prepareGather 4 fun i => if i < 3 then m2B c (f i) else last)
        (prepareGather 128 g) 0 b 4 =
      c * dotGFArr (prepareGather 3 f) (prepareGather 128 g) 0 b 3 + last * g (b+3) := by
  rw [gather_sum _ _ _ _ _ _ _ (by omega) hb,gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
    sum_range_succ,mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
  · simp only [Nat.zero_add,ite_eq_left (mem_range.mp hi),m2B_mul,mul_assoc]
  · simp

theorem edgeInput_eq (eq : Equation) (t : Nat) (u : List FE2) (c : LaneRow)
    (s : Array (FE2 × FE2)) (bank : Array PageSums) :
    let v := make eq t
    let r := row u c
    edgeInput v r (lowPairs v) (edges v r) s bank = inputWith v r s bank := by
  intro v r
  funext l
  unfold edgeInput
  split
  · rfl
  · next ok =>
    have hl : l < 17 := by simp at ok; omega
    let base := 573842+450*l
    have ranges : base%256+10 ≤ 256 ∧ (base+442)%256+7 ≤ 256 := by
      unfold base
      interval_cases l <;> decide
    obtain ⟨x,xs,hx⟩ : ∃ x xs, r.statePoint.take 8 = x::xs := by
      change ∃ x xs, u.take 8 = x::xs
      cases u with
      | nil => simp [r,row] at ok
      | cons x xs => exact ⟨x,xs.take 7,rfl⟩
    obtain ⟨y,ys,hy⟩ : ∃ y ys, v.stateLow = y::ys := ⟨_,_,rfl⟩
    have hr : r.digit = eqAtFB (x::xs) := by
      change (table (r.statePoint.take 8)).read = _
      rw [table_eq,hx]
    have hv : v.low = eqAtFB (y::ys) := by
      change (table v.stateLow).read = _
      rw [table_eq,hy]
    have ht : v.stateLow.tail = ys := by rw [hy]; rfl
    have h0 : r.statePoint.headD 0 = x := by
      have hh := congrArg (fun z : List FE2 => z.headD 0) hx
      have he (z : List FE2) : (z.take 8).headD 0 = z.headD 0 := by cases z <;> rfl
      exact (he _).symm.trans hh
    have h1 : v.stateLow.headD 0 = y := by rw [hy]; rfl
    have rd : r.digits = prepareGather 256 r.digit := rfl
    have vm : v.mirror = prepareGather 512 v.low := rfl
    have hfirst : firstEdge v (edges v r) (lowPairs v) base = shifted v r 2038 base 10 := by
      have g := edgeGather r v x y xs ys hr hv ht 123 (base%256/2) 5 (by omega)
      rw [show 2*(base%256/2)=base%256 by unfold base; omega] at g
      have hs := scaleEdge (fun i => pairWeight r (123+i)) (table v.stateLow.tail).read
        (m2B (r.page 7) (1+x+y)) (base%256/2) 5 (by omega)
      unfold lowPairs at g
      simp only [firstEdge,edges,h0,h1,lowPairs]
      rw [hs]
      simp only [shifted,rd,vm,min_eq_left (by omega : 10 ≤ 256-base%256),
        ↓reduceIte,add_zero,m2B_mul,show 2038%256=246 by decide,show 2038/256=7 by decide]
      rw [gather_sum 256 512 _ _ _ _ _ (by omega) (by omega),mul_assoc,g]
      ac_rfl
    have hlast : lastEdge v (edges v r) (lowPairs v) (base+442) = shifted v r 2480 (base+442) 7 := by
      have g := edgeGather r v x y xs ys hr hv ht 88 ((base+442)%256/2) 3 (by omega)
      rw [show 2*((base+442)%256/2)=(base+442)%256 by unfold base; omega] at g
      have hs := extendEdge (fun i => pairWeight r (88+i)) (table v.stateLow.tail).read
        (m2B (r.page 9) (1+x+y)) (m2B (m2B (r.page 9) (r.digit 182)) (1+y))
        ((base+442)%256/2) (by omega)
      have he : v.low ((base+442)%256+6) =
          (1+y) * (table v.stateLow.tail).read ((base+442)%256/2+3) := by
        rw [hv,table_eq,ht,eqAtFB_eq,eqAtFB_eq,eqAtF,
          show ((base+442)%256+6)%2=0 by unfold base; omega,
          show ((base+442)%256+6)/2=(base+442)%256/2+3 by omega]
        rfl
      unfold lowPairs at g
      simp only [lastEdge,edges,h0,h1,lowPairs]
      rw [hs]
      simp only [shifted,rd,vm,min_eq_left (by omega : 7 ≤ 256-(base+442)%256),
        ↓reduceIte,add_zero,m2B_mul,show 2480%256=176 by decide,show 2480/256=9 by decide]
      rw [gather_sum 256 512 _ _ _ _ _ (by omega) (by omega),sum_range_succ,
        mul_assoc (r.page 9) (1+x+y),g,he]
      ring
    dsimp only [inputWith]
    rw [hfirst,hlast]

theorem priorPair_eq (eq : Equation) (t : Nat) (f : Nat → FE2) (l : Nat) :
    let v := make eq t
    (∑ i ∈ range 5, priorPair v f i * v.stateCore (625+5*l+i)) =
      ∑ i ∈ range 10, f i * v.high (1250+(10*l+i)) := by
  intro v
  have pair (j i : Nat) (hi : i < 2) :
      v.high (2*j+i) = v.stateTop i * v.stateCore j :=
    stateHighPair _ _ _ j i hi
  rw [sum_range_mulW 2 5]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range_succ,Finset.sum_range_one,
    show 1250+(10*l+(0+2*i)) = 2*(625+5*l+i)+0 by omega,
    show 1250+(10*l+(1+2*i)) = 2*(625+5*l+i)+1 by omega,
    pair _ 0 (by decide),pair _ 1 (by decide)]
  simp only [priorPair,m2B_mul,add_mul,mul_assoc,Nat.zero_add,Nat.add_comm 1 (2*i)]

theorem bottomState_eq (eq : Equation) (t : Nat) (r : Row) (l : Nat) (hl : l < 25) :
    let v := make eq t
    (bottomState v r).read l =
      (laneState v r false).read l + r.col.seg.getD 0 0 * (previous v r).read l := by
  intro v
  have hc : v.laneCore = Kernel.columns (prepareGather 750 (fun j => v.stateCore (laneIndex j))) := rfl
  have ht : v.tiles = prepareGather 250 (fun i => v.high (1250+i)) := rfl
  have prev : (previous v r).read l = dotGFArr (prepareGather 10 (priorTiles v r).read) v.tiles 0 (10*l) 10 := rfl
  simp only [bottomState,laneState,laneReader,hc,Kernel.dot_eq,prev,ht,
    Bool.false_eq_true,↓reduceIte]
  rw [gather_sum 30 750 _ _ _ _ _ (by decide) (by omega),
    gather_sum 25 750 _ _ _ _ _ (by decide) (by omega),
    gather_sum 10 250 _ _ _ _ _ (by decide) (by omega)]
  simp only [Nat.zero_add]
  rw [show (30 : Nat) = 25+5 by decide, sum_range_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (mem_range.mp hi)]
  · rw [← priorPair_eq eq t (priorTiles v r).read l,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [ite_eq_right (by omega : ¬ 25+i < 25),Nat.add_sub_cancel_left,m2B_mul,mul_assoc,
        show laneIndex ((25+5)*l+(25+i)) = 625+5*l+i by unfold laneIndex; omega]

theorem bottomSum_eq (eq : Equation) (t : Nat) (r : Row) (msg inp : Nat → FE2) :
    let v := make eq t
    bottomSum v r (bottomState v r).read msg inp =
      edgeSum v r (laneState v r false).read (previous v r).read msg inp := by
  intro v
  rw [bottomSum,edgeSum,sumRangeFE2_eq,sumRangeFE2_eq]
  refine sum_congr rfl fun l hl => ?_
  rw [bottomState_eq eq t r l (mem_range.mp hl)]
  split <;> simp only [m2B_mul,mul_add,mul_zero,add_assoc,v]

theorem laneCoefficient_eq (eq : Equation) (t : Nat) (x y : FE2) :
    laneCoefficient (make eq t) x y =
      m2B (make eq t).d0 x + m2B (make eq t).d1 y := by
  rw [laneCoefficient,laneMul_eq,show (make eq t).d0 = 1+(make eq t).d1 by rfl,
    m2B_mul,m2B_mul,m2B_mul,mul_add,add_mul,one_mul,add_assoc]

theorem parentAt_eq (eq : Equation) (t : Nat) (r : Row) (w : Array (FE2 × FE2)) :
    let v := make eq t
    parentAt v (parentPositions v) r w = parent v r w := by
  simp only [parentAt,parentPositions,cache_eq,laneCoefficient_eq,parent,m2B_mul,mul_comm]

theorem edgePart_eq (eq : Equation) (t : Nat) (r : Result) (k : Nat) :
    let v := make eq t
    edgePart v (parentPositions v) (lowPairs v) ((endpointsWith upperRow r).read k) =
      windowPart v ((endpointsWith upperRow r).read k) := by
  intro v
  have aux (u : List FE2) (c : LaneRow) (b : Row) (mu scale : FE2) (w : Array (FE2 × FE2)) :
      edgePart v (parentPositions v) (lowPairs v) ⟨row u c,b,mu,scale,w⟩ =
      windowPart v ⟨row u c,b,mu,scale,w⟩ := by
    simp only [edgePart,parentAt_eq eq t,bottomSum_eq eq t,edgeInput_eq eq t,windowPart,layer,Bool.false_eq_true,↓reduceIte,
      laneSumUsing,edgeSum,v]
  simp only [endpointsWith,Array.getElem_ofFn]
  apply aux

theorem digitWindows_eq (u : Nat → FE2) (p : List FE2) (w : Nat → FE2)
    (base count l : Nat) (hp : p.length = 4) (hl : base ≤ 32-l) :
    (digitWindows u p w base count).read l =
      (windows16 u (prepareGather 16 (table p).read) w).read l := by
  simp only [digitWindows,readWindow,fastWindows_eq,foldWindows_eq,windows16,table_eq]
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),hp]
  simp only [Nat.one_mul,show base+(32-l-base)=32-l by omega,← Nat.add_assoc,
    Nat.zero_add,m2B_mul,eqAtFB_eq]
  rfl

theorem messageFast_eq (eq : Equation) (t : Nat) (r : Row) (len : eq.alphas.size = 12)
    (l : Nat) (hl : l < 17) :
    (messageFast (make eq t) r).read l = (message (make eq t) r).read l := by
  let v := make eq t
  have hs : v.stateLow.length = 8 := by simp [v,make,len]
  have hin (w : Nat → FE2) :
      (digitWindows r.input.middle (v.stateLow.drop 4) w 0 19).read =
        (windows16 r.input.middle v.input.middleDigits w).read := by
    funext j
    rw [digitWindows_eq _ _ _ _ _ _ (by simp [hs]) (Nat.zero_le _)]
    rfl
  change (messageFast v r).read l = (message v r).read l
  simp only [messageFast,middleWindow,message,finishMessage,cacheMiddle,hin,cache_eq]
  rw [digitWindows_eq _ _ _ _ _ _ (by simp [hs]) (by omega)]
  rfl

theorem message_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow)
    (len : eq.alphas.size = 12) (l : Nat) (hl : l < 17) :
    (messageFast (make eq t) (row p c)).read l =
      ∑ i ∈ range (if l < 14 then 2038 else 2037),
        src (row p c) i * dst (make eq t) (538602+17*i+l) := by
  rw [messageFast_eq eq t _ len l hl]
  let v := make eq t
  let r := row p c
  have full := msg_full v r (fun i hi => digits16 (p.take 8) r.page 128 27 i hi)
    (fun i hi => digits16 (FaceTwist.applyTwist t dualCoordinates.2.1 ::
      ((eq.alphas.toList.map (FaceTwist.applyTwist t)).drop 4).take 7) v.high 35865 480 i hi)
    rfl rfl rfl rfl l hl
  let off := if l < 14 then 246 else 245
  have h : 245 ≤ off ∧ off ≤ 246 := by unfold off; split <;> decide
  have low : dotGFArr r.digits v.streamLow off (11*l+(off-245)) (256-off) =
      ∑ j ∈ range (256-off), r.digit (off+j) * v.low (234+17*(off+j)+l) := by
    rw [show r.digits = prepareGather 256 r.digit by rfl,
      show v.streamLow = prepareGather (17*11) (fun j => v.low (234+17*(245+j%11)+j/11)) by rfl,
      gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show (11*l+(off-245)+j)/11 = l by omega,
      show 245+(11*l+(off-245)+j)%11 = off+j by omega]
  let f := fun i => src r i * dst v (538602+17*i+l)
  have cut := sum_range_add f (1792+off) (256-off)
  rw [show 1792+off+(256-off)=2048 by omega] at cut
  change streamSum v r l - m2B (m2B (r.page 7) (v.high (2103+17+17*7)))
    (dotGFArr r.digits v.streamLow off (11*l+(off-245)) (256-off)) =
    ∑ i ∈ range (if l < 14 then 2038 else 2037), f i
  rw [show (if l < 14 then 2038 else 2037) = 1792+off by unfold off; split <;> decide,
    m2B_mul,m2B_mul,low,msg_part v r (fun i => low_periodic eq t i len) l hl,
    sub_eq_iff_eq_add,full]
  exact cut

end Trial.Entry.Capture.Sponge

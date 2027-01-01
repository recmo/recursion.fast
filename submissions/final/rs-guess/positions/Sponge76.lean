import Bridge76
import SpeedRows
import SpeedTwist

section
namespace Trial.Entry.Kernel
open Polynomial Lvm Lvm.FK Lvm6.V
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
abbrev proj := AdjoinRoot.mk ((X : (ZMod 2)[X])^64)
theorem gone (a : (ZMod 2)[X]) : proj (X^64*a) = 0 := by
  rw [map_mul,AdjoinRoot.mk_self,zero_mul]
theorem unique (u v : UInt64) (h : proj (P u) = proj (P v)) : u = v := by
  rw [← sub_eq_zero,← map_sub,AdjoinRoot.mk_eq_zero] at h
  obtain ⟨z,hz⟩ := h
  apply P_inj
  ext i
  by_cases hi : i < 64
  · have e := congrArg (fun p : (ZMod 2)[X] => p.coeff i) hz
    simpa [coeff_sub,coeff_X_pow_mul',show ¬ 64 ≤ i by omega,sub_eq_zero] using e
  · rw [coeff_P_of_ge u (by omega), coeff_P_of_ge v (by omega)]
theorem bprod (x y : UInt64) : proj (P (bmul64 x y)) = proj (P x) * proj (P y) := by
  rw [bmul64_eq_lo,← map_mul,← P_clmul64,map_add,gone,add_zero]
theorem shift (x k r : UInt64) (hk : k.toNat < 64) (hr : r.toNat = 64-k.toNat)
    (hp : 0 < k.toNat) :
    proj (P (x <<< k)) = proj (P x)*proj X^k.toNat := by
  have h : (x <<< k).toBitVec = x.toBitVec <<< k.toNat := by simp [Nat.mod_eq_of_lt hk]
  have g : (x >>> r).toBitVec = x.toBitVec >>> (64-k.toNat) := by
    simp [hr,Nat.mod_eq_of_lt (by omega : 64-k.toNat < 64)]
  rw [P_shiftLeft x k.toNat hk.le h g,map_sub,gone,sub_zero,map_mul,map_pow]
end
@[inline] def join (s a b c : UInt64) := a ^^^ (b <<< (s+s)) ^^^ ((c ^^^ a ^^^ b) <<< s)
theorem split (x y a b c d s r t : UInt64) (hs : s.toNat < 32) (hp : 0 < s.toNat)
    (hr : r.toNat = 64-s.toNat) (ht : t.toNat = 64-(s+s).toNat)
    (hx : x = a ^^^ (b <<< s)) (hy : y = c ^^^ (d <<< s)) :
    join s (bmul64 a c) (bmul64 b d) (bmul64 (a ^^^ b) (c ^^^ d)) = bmul64 x y := by
  have e : (s+s).toNat = s.toNat+s.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  apply unique
  simp only [join,hx,hy,P_xor,map_add,shift _ s r (by omega) hr hp,
    shift _ (s+s) t (by omega) ht (by omega),bprod,e,pow_add]
  have two := congrArg proj ZMod2Poly.two_eq_zero
  rw [map_ofNat,map_zero] at two
  linear_combination (proj X ^ s.toNat * (proj (P a) * proj (P c) + proj (P b) * proj (P d))) * two
@[inline] def base (x y : UInt64) := (x*y) &&& 0x1111111111111111
theorem base_eq (x y : UInt64)
    (hx : x &&& 0x1111111111111111 = x) (hy : y &&& 0x1111111111111111 = y) :
    base x y = bmul64 x y := by
  have mask (a : UInt64) (ha : a &&& 0x1111111111111111 = a) :
      a &&& 0x2222222222222222 = 0 ∧ a &&& 0x4444444444444444 = 0 ∧ a &&& 0x8888888888888888 = 0 := by
    rw [← ha,UInt64.and_assoc,UInt64.and_assoc,UInt64.and_assoc]
    simp
  obtain ⟨h1,h2,h3⟩ := mask x hx
  obtain ⟨h4,h5,h6⟩ := mask y hy
  simp [base,bmul64,hx,hy,h1,h2,h3,h4,h5,h6]
theorem maskShift (x k m : UInt64) :
    (((x >>> k) &&& m) <<< k) = x &&& (m <<< k) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let n := (k.toBitVec % 64).toNat
  change (((x.toBitVec >>> n) &&& m.toBitVec) <<< n).getLsbD i = (x.toBitVec &&& (m.toBitVec <<< n)).getLsbD i
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  by_cases h : i < n
  · simp [h]
  · simp [hi,h,show n + (i-n) = i by omega]
theorem maskXor (a b m : UInt64) :
    (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and,UInt64.toBitVec_xor,BitVec.getLsbD_and,BitVec.getLsbD_xor]
  cases m.toBitVec.getLsbD i <;> simp
theorem maskAdd (a b m : UInt64) : (m &&& a) ^^^ (m &&& b) = m &&& (a ^^^ b) := by
  rw [UInt64.and_comm m,UInt64.and_comm m,← maskXor,UInt64.and_comm]
@[inline] def half (x y : UInt64) :=
  let a := x &&& 0x1111111111111111
  let b := (x >>> 2) &&& 0x1111111111111111
  let c := y &&& 0x1111111111111111
  let d := (y >>> 2) &&& 0x1111111111111111
  join 2 (base a c) (base b d) (base (a ^^^ b) (c ^^^ d))
theorem half_eq (x y : UInt64) (hx : x &&& 0x5555555555555555 = x)
    (hy : y &&& 0x5555555555555555 = y) : half x y = bmul64 x y := by
  have parts (z : UInt64) (hz : z &&& 0x5555555555555555 = z) :
      z = (z &&& (0x1111111111111111 : UInt64)) ^^^ (((z >>> 2) &&& (0x1111111111111111 : UInt64)) <<< 2) := by
    rw [maskShift,maskAdd]; exact hz.symm
  unfold half
  dsimp only
  rw [base_eq _ _ (by simp only [UInt64.and_assoc,UInt64.and_self]) (by simp only [UInt64.and_assoc,UInt64.and_self]),
    base_eq _ _ (by simp only [UInt64.and_assoc,UInt64.and_self]) (by simp only [UInt64.and_assoc,UInt64.and_self]),
    base_eq _ _ (by simp only [maskXor,UInt64.and_assoc,UInt64.and_self]) (by simp only [maskXor,UInt64.and_assoc,UInt64.and_self])]
  exact split _ _ _ _ _ _ 2 62 60 (by decide) (by decide) rfl rfl (parts x hx) (parts y hy)
@[inline] def fast (x y : UInt64) :=
  let a := x &&& 0x5555555555555555
  let b := (x >>> 1) &&& 0x5555555555555555
  let c := y &&& 0x5555555555555555
  let d := (y >>> 1) &&& 0x5555555555555555
  join 1 (half a c) (half b d) (half (a ^^^ b) (c ^^^ d))
theorem fast_eq (x y : UInt64) : fast x y = bmul64 x y := by
  have parts (z : UInt64) :
      z = (z &&& (0x5555555555555555 : UInt64)) ^^^ (((z >>> 1) &&& (0x5555555555555555 : UInt64)) <<< 1) := by
    rw [maskShift,maskAdd]; exact UInt64.and_neg_one.symm
  unfold fast
  dsimp only
  rw [half_eq _ _ (by simp only [UInt64.and_assoc,UInt64.and_self]) (by simp only [UInt64.and_assoc,UInt64.and_self]),
    half_eq _ _ (by simp only [UInt64.and_assoc,UInt64.and_self]) (by simp only [UInt64.and_assoc,UInt64.and_self]),
    half_eq _ _ (by simp only [maskXor,UInt64.and_assoc,UInt64.and_self]) (by simp only [maskXor,UInt64.and_assoc,UInt64.and_self])]
  exact split _ _ _ _ _ _ 1 63 62 (by decide) (by decide) rfl rfl (parts x) (parts y)
end Trial.Entry.Kernel
namespace Trial.Entry.Kernel
open Lvm Lvm.E2V Lvm6 Lvm6.V Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

-- Both levels of the even/odd split use three ordinary products.
-- Store their nine operands once, since the 25 lanes share the left
-- factors and all 32 rows share the right factors.
structure Nine where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64
  i : UInt64

@[inline] def low (x : UInt64) := x &&& 0x1111111111111111
@[inline] def high (x : UInt64) := low (x >>> 2)

@[inline] def spread (x : UInt64) : Nine :=
  let a := x &&& 0x5555555555555555
  let b := (x >>> 1) &&& 0x5555555555555555
  let c := a ^^^ b
  ⟨low a, high a, low a ^^^ high a, low b, high b, low b ^^^ high b,
    low c, high c, low c ^^^ high c⟩

@[inline] def collapse (a b c : UInt64) := join 2 (low a) (low b) (low c)
@[inline] def result (a b c d e f g h i : UInt64) :=
  join 1 (collapse a b c) (collapse d e f) (collapse g h i)

theorem join_add (s a b c x y z : UInt64) :
    join s (a ^^^ x) (b ^^^ y) (c ^^^ z) = join s a b c ^^^ join s x y z := by
  simp only [join,UInt64.shiftLeft_xor]
  ac_rfl

theorem result_add (a b c d e f g h i x y : UInt64) :
    let l := spread x
    let r := spread y
    result (a ^^^ l.a*r.a) (b ^^^ l.b*r.b) (c ^^^ l.c*r.c)
      (d ^^^ l.d*r.d) (e ^^^ l.e*r.e) (f ^^^ l.f*r.f)
      (g ^^^ l.g*r.g) (h ^^^ l.h*r.h) (i ^^^ l.i*r.i) =
      result a b c d e f g h i ^^^ bmul64 x y := by
  simp only [result,collapse,low,maskXor,join_add]
  rw [← fast_eq]
  rfl

-- Keep all six projections in a single allocation per factor.
structure Wide where
  r_a : UInt64
  r_b : UInt64
  r_c : UInt64
  r_d : UInt64
  r_e : UInt64
  r_f : UInt64
  r_g : UInt64
  r_h : UInt64
  r_i : UInt64
  i_a : UInt64
  i_b : UInt64
  i_c : UInt64
  i_d : UInt64
  i_e : UInt64
  i_f : UInt64
  i_g : UInt64
  i_h : UInt64
  i_i : UInt64
  m_a : UInt64
  m_b : UInt64
  m_c : UInt64
  m_d : UInt64
  m_e : UInt64
  m_f : UInt64
  m_g : UInt64
  m_h : UInt64
  m_i : UInt64
  rr_a : UInt64
  rr_b : UInt64
  rr_c : UInt64
  rr_d : UInt64
  rr_e : UInt64
  rr_f : UInt64
  rr_g : UInt64
  rr_h : UInt64
  rr_i : UInt64
  ri_a : UInt64
  ri_b : UInt64
  ri_c : UInt64
  ri_d : UInt64
  ri_e : UInt64
  ri_f : UInt64
  ri_g : UInt64
  ri_h : UInt64
  ri_i : UInt64
  rm_a : UInt64
  rm_b : UInt64
  rm_c : UInt64
  rm_d : UInt64
  rm_e : UInt64
  rm_f : UInt64
  rm_g : UInt64
  rm_h : UInt64
  rm_i : UInt64

def wide (x : GatherFactor) : Wide :=
  let r := spread x.re
  let i := spread x.im
  let m := spread x.mix
  let rr := spread x.reversedRe
  let ri := spread x.reversedIm
  let rm := spread x.reversedMix
  ⟨r.a, r.b, r.c, r.d, r.e, r.f, r.g, r.h, r.i,
   i.a, i.b, i.c, i.d, i.e, i.f, i.g, i.h, i.i,
   m.a, m.b, m.c, m.d, m.e, m.f, m.g, m.h, m.i,
   rr.a, rr.b, rr.c, rr.d, rr.e, rr.f, rr.g, rr.h, rr.i,
   ri.a, ri.b, ri.c, ri.d, ri.e, ri.f, ri.g, ri.h, ri.i,
   rm.a, rm.b, rm.c, rm.d, rm.e, rm.f, rm.g, rm.h, rm.i⟩

-- Combine only after the last word. Eight shifts, the masks and the
-- cross-term additions then run once per component instead of per tap.
@[specialize] def component (sa sb sc sd se sf sg sh si : Wide → UInt64) (A B : @& Array Wide) (stop i j : USize)
    (ha : stop.toNat ≤ A.size ∧ stop.toNat < 1073741824) (hb : j.toNat + (stop.toNat-i.toNat) ≤ B.size)
    (hs : B.size < 1073741824) (a b c d e f g h k : UInt64) : UInt64 :=
  if lt : i < stop then
    have hi : i.toNat < stop.toNat := lt
    have hu : stop.toNat < 1073741824 := by omega
    have hi' := usize_toNat_add_one i (by omega)
    have hj' := usize_toNat_add_one j (by omega)
    let l := A.uget i (by omega)
    let r := B.uget j (by omega)
    component sa sb sc sd se sf sg sh si A B stop (i+1) (j+1) ha (by omega) hs
      (a ^^^ sa l * sa r) (b ^^^ sb l * sb r) (c ^^^ sc l * sc r)
      (d ^^^ sd l * sd r) (e ^^^ se l * se r) (f ^^^ sf l * sf r)
      (g ^^^ sg l * sg r) (h ^^^ sh l * sh r) (k ^^^ si l * si r)
  else result a b c d e f g h k
termination_by stop.toNat - i.toNat
decreasing_by omega

def prepare (A : Array GatherFactor) := A.map wide

def prod (A B : Array GatherFactor) (off t : Nat) :=
  multiplyGatherFactors (A.getD t gf0) (B.getD (off+t) gf0)

theorem component_eq (A B : Array GatherFactor) (off : Nat)
    (f : GatherFactor → UInt64) (p : U6 → UInt64)
    (sa sb sc sd se sf sg sh si : Wide → UInt64) (proj : ∀ x, sa (wide x) = (spread (f x)).a ∧
      sb (wide x) = (spread (f x)).b ∧
      sc (wide x) = (spread (f x)).c ∧
      sd (wide x) = (spread (f x)).d ∧
      se (wide x) = (spread (f x)).e ∧
      sf (wide x) = (spread (f x)).f ∧
      sg (wide x) = (spread (f x)).g ∧
      sh (wide x) = (spread (f x)).h ∧
      si (wide x) = (spread (f x)).i)
    (hp : ∀ x y, p (multiplyGatherFactors x y) = bmul64 (f x) (f y))
    (pa : ∀ x y, p (U6.add x y) = p x ^^^ p y)
    (stop i j : USize)
    (ha : stop.toNat ≤ (prepare A).size ∧ stop.toNat < 1073741824)
    (hb : j.toNat + (stop.toNat-i.toNat) ≤ (prepare B).size)
    (hs : (prepare B).size < 1073741824) (hj : j.toNat = off + i.toNat)
    (a b c d e f' g h k : UInt64) (u : U6) (hu : p u = result a b c d e f' g h k) :
    component sa sb sc sd se sf sg sh si (prepare A) (prepare B) stop i j ha hb hs a b c d e f' g h k =
      p (goSumU (prod A B off) i.toNat stop.toNat u.l0 u.l1 u.lm u.h0 u.h1 u.hm) := by
  rw [component,goSumU]
  split
  · next lt =>
      have hi : i.toNat < stop.toNat := lt
      have hi' := usize_toNat_add_one i (by omega)
      have hj' := usize_toNat_add_one j (by omega)
      rw [ite_eq_left hi]
      have hA : i.toNat < A.size := by simp only [prepare,Array.size_map] at ha; omega
      have hB : j.toNat < B.size := by simp only [prepare,Array.size_map] at hb; omega
      dsimp only
      rw [← hi']
      refine component_eq A B off f p sa sb sc sd se sf sg sh si proj hp pa stop (i+1) (j+1) ha (by omega) hs (by omega) _ _ _ _ _ _ _ _ _ (u.add (prod A B off i.toNat)) ?_
      rw [pa,hu,prod,hp,← hj]
      have hproj (x : GatherFactor) := proj x
      obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9⟩ := hproj A[i.toNat]
      obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9⟩ := hproj B[j.toNat]
      simp only [Array.uget,prepare,Array.getElem_map,p1,p2,p3,p4,p5,p6,p7,p8,p9,
        q1,q2,q3,q4,q5,q6,q7,q8,q9,Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hA,Array.getElem?_eq_getElem hB,Option.getD_some]
      exact (result_add _ _ _ _ _ _ _ _ _ _ _).symm
  · next lt =>
      have hi : ¬ i.toNat < stop.toNat := lt
      rw [ite_eq_right hi]
      exact hu.symm
termination_by stop.toNat - i.toNat
decreasing_by omega

structure Columns where
  raw : Array GatherFactor
  data : Array Wide

@[noinline] def columns (A : Array GatherFactor) : Columns := ⟨A,prepare A⟩

-- Check both prepared arrays once for all six components of a lane.
@[inline] def run (sa sb sc sd se sf sg sh si : Wide → UInt64) (A B : @& Array Wide) (off n : Nat)
    (h : n ≤ A.size ∧ off+n ≤ B.size ∧ B.size < 1073741824) : UInt64 :=
    have hn := usize_toNat_ofNat_lt n (by omega)
    have ho := usize_toNat_ofNat_lt off (by omega)
    component sa sb sc sd se sf sg sh si A B (USize.ofNat n) 0 (USize.ofNat off)
      (by omega) (by rw [USize.toNat_zero]; omega) h.2.2 0 0 0 0 0 0 0 0 0

theorem run_eq (A B : Array GatherFactor) (off n : Nat)
    (bound : n ≤ A.size ∧ off+n ≤ B.size ∧ B.size < 1073741824)
    (f : GatherFactor → UInt64) (p : U6 → UInt64)
    (sa sb sc sd se sf sg sh si : Wide → UInt64) (proj : ∀ x, sa (wide x) = (spread (f x)).a ∧
      sb (wide x) = (spread (f x)).b ∧
      sc (wide x) = (spread (f x)).c ∧
      sd (wide x) = (spread (f x)).d ∧
      se (wide x) = (spread (f x)).e ∧
      sf (wide x) = (spread (f x)).f ∧
      sg (wide x) = (spread (f x)).g ∧
      sh (wide x) = (spread (f x)).h ∧
      si (wide x) = (spread (f x)).i)
    (hp : ∀ x y, p (multiplyGatherFactors x y) = bmul64 (f x) (f y))
    (pa : ∀ x y, p (U6.add x y) = p x ^^^ p y) (pz : p U6.zero = 0) :
    run sa sb sc sd se sf sg sh si (prepare A) (prepare B) off n (by simpa [prepare] using bound) =
      p (goSumU (prod A B off) 0 n 0 0 0 0 0 0) := by
  have hn := usize_toNat_ofNat_lt n (by omega)
  have ho := usize_toNat_ofNat_lt off (by omega)
  unfold run
  have e := component_eq A B off f p sa sb sc sd se sf sg sh si proj hp pa (USize.ofNat n) 0 (USize.ofNat off)
    (by simp only [prepare,Array.size_map]; omega)
    (by simp only [prepare,Array.size_map,USize.toNat_zero]; omega)
    (by simpa [prepare] using bound.2.2)
    (by rw [ho,USize.toNat_zero,Nat.add_zero]) 0 0 0 0 0 0 0 0 0 U6.zero pz
  refine e.trans ?_
  rw [hn,USize.toNat_zero]
  rfl

@[noinline] def dot (A B : @& Columns) (off n : Nat) :=
  if h : n ≤ A.data.size ∧ off+n ≤ B.data.size ∧ B.data.size < 1073741824 then
    (U6.mk (run Wide.r_a Wide.r_b Wide.r_c Wide.r_d Wide.r_e Wide.r_f Wide.r_g Wide.r_h Wide.r_i A.data B.data off n h) (run Wide.i_a Wide.i_b Wide.i_c Wide.i_d Wide.i_e Wide.i_f Wide.i_g Wide.i_h Wide.i_i A.data B.data off n h) (run Wide.m_a Wide.m_b Wide.m_c Wide.m_d Wide.m_e Wide.m_f Wide.m_g Wide.m_h Wide.m_i A.data B.data off n h)
      (run Wide.rr_a Wide.rr_b Wide.rr_c Wide.rr_d Wide.rr_e Wide.rr_f Wide.rr_g Wide.rr_h Wide.rr_i A.data B.data off n h) (run Wide.ri_a Wide.ri_b Wide.ri_c Wide.ri_d Wide.ri_e Wide.ri_f Wide.ri_g Wide.ri_h Wide.ri_i A.data B.data off n h) (run Wide.rm_a Wide.rm_b Wide.rm_c Wide.rm_d Wide.rm_e Wide.rm_f Wide.rm_g Wide.rm_h Wide.rm_i A.data B.data off n h)).fin
  else dotGFArr A.raw B.raw 0 off n

theorem dot_eq (A B : Array GatherFactor) (off n : Nat) :
    dot (columns A) (columns B) off n = dotGFArr A B 0 off n := by
  unfold dot columns
  by_cases bound : n ≤ A.size ∧ off+n ≤ B.size ∧ B.size < 1073741824
  · rw [dite_eq_left (by simpa [prepare] using bound)]
    have h := run_eq A B off n bound
    rw [h GatherFactor.re U6.l0 Wide.r_a Wide.r_b Wide.r_c Wide.r_d Wide.r_e Wide.r_f Wide.r_g Wide.r_h Wide.r_i (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) rfl,
        h GatherFactor.im U6.l1 Wide.i_a Wide.i_b Wide.i_c Wide.i_d Wide.i_e Wide.i_f Wide.i_g Wide.i_h Wide.i_i (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) rfl,
        h GatherFactor.mix U6.lm Wide.m_a Wide.m_b Wide.m_c Wide.m_d Wide.m_e Wide.m_f Wide.m_g Wide.m_h Wide.m_i (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) rfl,
        h GatherFactor.reversedRe U6.h0 Wide.rr_a Wide.rr_b Wide.rr_c Wide.rr_d Wide.rr_e Wide.rr_f Wide.rr_g Wide.rr_h Wide.rr_i (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) rfl,
        h GatherFactor.reversedIm U6.h1 Wide.ri_a Wide.ri_b Wide.ri_c Wide.ri_d Wide.ri_e Wide.ri_f Wide.ri_g Wide.ri_h Wide.ri_i (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) rfl,
        h GatherFactor.reversedMix U6.hm Wide.rm_a Wide.rm_b Wide.rm_c Wide.rm_d Wide.rm_e Wide.rm_f Wide.rm_g Wide.rm_h Wide.rm_i (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) rfl,dotGFArr_eq]
    simp only [Nat.zero_add,sumU]
    rfl
  · rw [dite_eq_right (by simpa [prepare] using bound)]

end Trial.Entry.Kernel
end

namespace Trial.Entry.Capture
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables

namespace Sponge
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- In compact word order a tile contains 128 consecutive pairs. Its
-- low bit is the second dual coordinate. The first selects a limb.
-- Split each 256-word tile into sixteen 16-word groups. The four low
-- bits are independent of the group and the higher bits select its weight.
structure Groups where
  digit : Nat → FE2
  page : Nat → FE2
  digits : Array GatherFactor
  pages : Array GatherFactor
  middle : Nat → FE2
  middleDigits : Array GatherFactor

structure View where
  d0 : FE2
  d1 : FE2
  low : Nat → FE2
  high : Nat → FE2
  mirror : Array GatherFactor
  tiles : Array GatherFactor
  streamLow : Array GatherFactor
  streamHigh : Array GatherFactor
  input : Groups
  stateLow : List FE2
  stateTop : Nat → FE2
  stateCore : Nat → FE2
  laneCore : Kernel.Columns

def cache (n : Nat) (f : Nat → FE2) : Built (Nat → FE2) :=
  let a := Array.ofFn fun i : Fin n => f i.val
  ⟨fun i => if h : i < n then a[i]'(by simpa [a] using h) else f i⟩

def table (p : List FE2) : Built (Nat → FE2) :=
  if p.length ≤ 8 then
    let a := eqKernelAFB p
    let n := 2^p.length
    ⟨fun i => a.getD (i%n) 0⟩
  else ⟨eqAtFB p⟩

-- State lanes read laneCore directly. Keep the high-page cache for the
-- previous outputs and the following pages, with direct evaluation elsewhere.
@[noinline] def highPages (f : Nat → FE2) : Built (Nat → FE2) :=
  let a := Array.ofFn fun i : Fin 1054 => f (1250+i.val)
  have ha : a.size = 1054 := by simp [a]
  ⟨fun j => if h : 1250 ≤ j ∧ j < 2304 then a[j-1250]'(by omega)
    else f j⟩

-- Pass the completed table to a separate consumer. Taking .read in
-- highTable itself rebuilds all 24 products inside each cache lookup.
@[noinline] def fillHigh (pairs : Built (Nat → FE2)) (poly : Array FE2) :=
  highPages (fun j =>
    m2B (pairs.read (2*(j/194)+j%2)) (poly.getD (j%194/2) 0))

@[noinline] def highTable (col top : Nat → FE2) (poly : Array FE2) :=
  fillHigh (cache 24 fun i => m2B (col (i/2)) (top (i%2))) poly

@[noinline] def fillGroups (lo mid : Built (Nat → FE2)) (high : Nat → FE2)
    (base count : Nat) : Groups :=
  let a := lo.read
  let b := mid.read
  let f := fun j => m2B (b (j%16)) (high (j/16))
  ⟨a,f,prepareGather 16 a,prepareGather count (fun j => f (base+j)),b,prepareGather 16 b⟩

@[noinline] def groups (x : List FE2) (high : Nat → FE2) (base count : Nat) : Groups :=
  fillGroups (table (x.take 4)) (table (x.drop 4)) high base count

def coreAt (col : Nat → FE2) (poly : Array FE2) (j : Nat) :=
  m2B (col (j/97)) (poly.getD (j%97) 0)

-- Transpose the six segments so one contiguous gather covers a lane.
def laneIndex (i : Nat) := 5*(25*(i%30/5)+i/30)+i%5

def make (eq : Equation) (t : Nat) : View :=
  let z := FaceTwist.applyTwist t
  let ws := eq.alphas.toList.map z
  let d := z dualCoordinates.1
  let low := (table (z dualCoordinates.2.1 :: (ws.drop 4).take 7)).read
  let col := (table (ws.take 4)).read
  let top := (table (ws.drop 11)).read
  let poly := eq.poly.map z
  let high := (highTable col top poly).read
  ⟨1+d,d,low,high,prepareGather 512 low,prepareGather 250 (fun i => high (1250+i)),
   prepareGather (17*11) (fun j => low (234+17*(245+j%11)+j/11)),
   prepareGather (18*8) (fun j => high (2103+j/8+17*(j%8))),
   groups (z dualCoordinates.2.1 :: (ws.drop 4).take 7) high 35865 480,
   z dualCoordinates.2.1 :: (ws.drop 4).take 7,top,coreAt col poly,
   Kernel.columns (prepareGather 750 (fun j => coreAt col poly (laneIndex j)))⟩

-- Page 14 contributes its lower half only. Rows 2560..3711 are
-- aliases of the last word of the lane.
def tailWeight (digit page : Nat → FE2) : FE2 :=
  let pages := sumRangeFE2 4 (fun j => page (10+j))
  let full := sumRangeFE2 256 digit
  let half := sumRangeFE2 128 digit
  m2B pages full + m2B (page 14) half

structure Row where
  digit : Nat → FE2
  page : Nat → FE2
  digits : Array GatherFactor
  pages : Array GatherFactor
  col : LaneRow
  input : Groups
  statePoint : List FE2
  padding : FE2

def row (x : List FE2) (col : LaneRow) : Row :=
  let digit := (table (x.take 8)).read
  let page := (table (x.drop 8)).read
  ⟨digit,page,prepareGather 256 digit,prepareGather 16 page,col,groups (x.take 8) page 128 27,x,tailWeight digit page⟩

def tail (r : Row) : FE2 := tailWeight r.digit r.page

-- Each pair of pages shares its column and polynomial factor.
-- Consume the completed tables before returning the page lookup.
-- Otherwise the generated code can rebuild them on each access.
@[noinline] def fillStateWeights (v : View) (r : Row) (lo : FE2)
    (bit rest : Built (Nat → FE2)) : Built (Nat → FE2) :=
  let s := m2B lo (m2B (bit.read 0) (v.stateTop 0) + m2B (bit.read 1) (v.stateTop 1))
  let pad := m2B (m2B r.padding (v.low 255)) (v.stateTop 1)
  ⟨fun i => let x := m2B s (rest.read i); if i = 4 then x + pad else x⟩

@[noinline] def stateWeightsBuilt (v : View) (r : Row) : Built (Nat → FE2) :=
  let lo := digitPair 8 (r.statePoint.take 8) v.stateLow
  let pages := r.statePoint.drop 8
  fillStateWeights v r lo (table (pages.take 1)) (table (pages.drop 1))

def stateWeights (v : View) (r : Row) := (stateWeightsBuilt v r).read

def state (v : View) (r : Row) : Built (Nat → FE2) :=
  let a := prepareGather 5 (stateWeights v r)
  ⟨fun l => dotGFArr a (prepareGather 750 v.stateCore) 0 (5*l) 5⟩

-- Keep both prepared arrays out of the generated lane callback.
@[noinline] def laneReader (a b : Kernel.Columns) (n : Nat) : Built (Nat → FE2) :=
  ⟨fun l => Kernel.dot a b (30*l) n⟩

-- Fold the segment weights into the five page weights once per row.
-- Reduce the accumulator once per lane instead of once per segment.
@[noinline] def laneState (v : View) (r : Row) (top : Bool) : Built (Nat → FE2) :=
  let start := if top then 0 else 1
  let n := 5*(6-start)
  let w := (cache 5 (stateWeightsBuilt v r).read).read
  let a := prepareGather n fun i => m2B (r.col.seg.getD (i/5+start) 0) (w (i%5))
  laneReader (Kernel.columns a) v.laneCore n

-- Gather the seven full tiles, the truncated eighth and the signature
-- together. Slot eight is unused, so the stride stays ten per lane.
def priorDigit (full : Nat → FE2) (last sig : FE2) (i : Nat) :=
  if i < 7 then full i else if i = 7 then last else if i = 9 then sig else 0

-- Previous outputs for the trace and the signature chain. The first
-- seven tiles are complete and the eighth ends at row 2036.
@[noinline] def priorTiles (v : View) (r : Row) : Built (Nat → FE2) :=
  let a := (Carry.pair 8 (r.statePoint.take 8) v.stateLow).2
  let prefix245 := a - dotGFArr r.digits v.mirror 246 245 10
  let b := m2B (r.digit 0) (v.low 255)
  let full := fun j => m2B a (r.page j) + m2B b (r.page (j+1))
  let last := m2B (r.page 7) prefix245
  let sig := m2B (r.page 9) (dotGFArr r.digits v.mirror 134 133 31)
  ⟨priorDigit full last sig⟩

def previous (v : View) (r : Row) : Built (Nat → FE2) :=
  let weights := prepareGather 10 (priorTiles v r).read
  ⟨fun l => dotGFArr weights v.tiles 0 (10*l) 10⟩

-- Restrict one source tile to the span before and after the
-- destination tile boundary. The mirrored table covers both fragments.
def shifted (v : View) (r : Row) (src dst len : Nat) : FE2 :=
  let lo := dst%256
  let hi := dst/256
  let stop := min len (256-lo)
  let a := m2B (v.high hi) (dotGFArr r.digits v.mirror (src%256) lo stop)
  let b := if stop = len then 0 else
    m2B (v.high (hi+1)) (dotGFArr r.digits v.mirror (src%256+stop) (lo+stop) (len-stop))
  m2B (r.page (src/256)) (a+b)

-- The 432 aligned source words form 27 groups. A destination offset
-- splits each group in two, with the second part carrying to the next.
def aligned (u v : Groups) (d : Nat) : FE2 :=
  let lo := d%16
  let hi := d/16-35865
  let a := dotGFArr u.digits v.digits 0 lo (16-lo)
  let b := dotGFArr u.digits v.digits (16-lo) 0 lo
  m2B a (dotGFArr u.pages v.pages 0 hi 27) +
    m2B b (dotGFArr u.pages v.pages 0 (hi+1) 27)

-- The 27 source groups meet at most three destination pages.
-- All 17 lanes use the same 16 possible offsets within a page.
abbrev PageSums := FE2 × FE2 × FE2

def pageSums (u v : Groups) (lo : Nat) : PageSums :=
  let n := 16-lo
  let m := min 16 (27-n)
  (dotGFArr u.pages v.middleDigits 0 lo n,
   dotGFArr u.pages v.middleDigits n 0 m,
   dotGFArr u.pages v.middleDigits (n+m) 0 (27-(n+m)))

@[noinline] def pageBank (u v : Groups) :=
  Array.ofFn fun i : Fin 16 => pageSums u v i.val

@[noinline] def pageRead (bank : Array PageSums) (high : Nat → FE2) (j : Nat) :=
  let w := bank.getD (j%16) (0,0,0)
  let a := m2B w.1 (high (j/16)) + m2B w.2.1 (high (j/16+1))
  if j%16 ≤ 5 then a else a + m2B w.2.2 (high (j/16+2))

def alignedFast (u v : Groups) (high : Nat → FE2) (d : Nat) :=
  let lo := d%16
  let hi := d/16
  let bank := pageBank u v
  let a := dotGFArr u.digits v.digits 0 lo (16-lo)
  let b := dotGFArr u.digits v.digits (16-lo) 0 lo
  m2B a (pageRead bank high hi) + m2B b (pageRead bank high (hi+1))

def inputX (v : View) (r : Row) (l : Nat) : FE2 :=
  let base := 573842+450*l
  shifted v r 2038 base 10 + alignedFast r.input v.input v.high (base+10) +
    shifted v r 2480 (base+442) 7

-- Each 450-word stride advances by two modulo 16. The 17 input
-- lanes therefore reuse eight splits of the low digit product.
def digitSplit (u v : Groups) (lo : Nat) : FE2 × FE2 :=
  (dotGFArr u.digits v.digits 0 lo (16-lo),
   dotGFArr u.digits v.digits (16-lo) 0 lo)

@[noinline] def splits (u v : Groups) :=
  Array.ofFn fun i : Fin 8 => digitSplit u v (2*i.val)

@[noinline] def inputWith (v : View) (r : Row) (s : Array (FE2 × FE2))
    (bank : Array PageSums) (l : Nat) :=
  let base := 573842+450*l
  let d := base+10
  let lo := d%16
  let hi := d/16
  let ab := s.getD (lo/2) (0,0)
  let a := m2B ab.1 (pageRead bank v.high hi)
  let mid := if lo = 0 then a else
    a + m2B ab.2 (pageRead bank v.high (hi+1))
  shifted v r 2038 base 10 + mid + shifted v r 2480 (base+442) 7

theorem inputWith_eq (v : View) (r : Row) :
    inputWith v r (splits r.input v.input) (pageBank r.input v.input) = inputX v r := by
  funext l
  have he : 2*((573842+450*l+10)%16/2) = (573842+450*l+10)%16 := by omega
  have hb : (573842+450*l+10)%16/2 < 8 := by omega
  simp only [inputWith,splits,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left hb,Option.getD_some,he,digitSplit,inputX,alignedFast]
  split
  · next h =>
      have hz (x y : Array GatherFactor) : dotGFArr x y 16 0 0 = 0 := by
        rw [dotGFArr_eq,sumU_eq]; simp
      simp only [h,Nat.sub_zero,hz,m2B_mul,zero_mul,add_zero]
  · rfl

-- 538602 = 2103*256 + 234. A source row 256*j+i accesses
-- tile 2103+17*j+floor((234+17*i+l)/256). A single dot across the
-- eight possible values of j suffices per offset and endpoint.
-- For stride 17, the low digit advances by one per word. Store three
-- copies with their respective carry weights for shifts up to 31.
@[noinline] def windows16 (u : Nat → FE2) (d : Array GatherFactor)
    (w : Nat → FE2) : Built (Nat → FE2) :=
  let a := prepareGather 48 fun i => m2B (u (i%16)) (w (i%16+(2-i/16)))
  ⟨fun l => dotGFArr a d (32-l) 0 16⟩

-- Pass each prepared window to a separate consumer. Otherwise the
-- generated lane closures can rebuild all 48 factors at each lookup.
@[noinline] def cacheMiddle (inner : Built (Nat → FE2)) :=
  cache 18 fun i => inner.read (14+i)

@[noinline] def finishMessage (v : View) (r : Row)
    (outer : Built (Nat → FE2)) : Built (Nat → FE2) :=
  let tailScale := m2B (r.page 7) (v.high (2103+17+17*7))
  ⟨fun l =>
    let off := if l < 14 then 246 else 245
    outer.read (10+l) - m2B tailScale
      (dotGFArr r.digits v.streamLow off (11*l+(off-245)) (256-off))⟩

-- 234 = 14*16 + 10. The bottom digit contributes a carry in 0..2
-- to the middle window. Only the last 11 words can need correction.
def message (v : View) (r : Row) : Built (Nat → FE2) :=
  let w := (cache 18 (fun q => dotGFArr r.pages v.streamHigh 0 (8*q) 8)).read
  let inner := windows16 r.input.middle v.input.middleDigits w
  let mid := cacheMiddle inner
  let outer := windows16 r.input.digit v.input.digits mid.read
  finishMessage v r outer

-- Evaluate adjacent windows with the same four equality weights.
-- The recursive call shares each suffix between two neighboring outputs.
@[noinline] def mixWindows (x : FE2) (n step : Nat) (a : Built (Nat → FE2)) :=
  cache n fun j =>
    let b := a.read j
    b + m2B x (b + a.read (j+step))

def foldWindows (f : Nat → FE2) : List FE2 → Nat → Nat → Built (Nat → FE2)
  | [], n, _ => cache n f
  | x :: xs, n, step =>
    mixWindows x n step (foldWindows f xs (n+step) (2*step))

-- Carry both offsets as machine words through the whole window.
def windowLoop (x : @& FE2) (a : @& Array FE2) (n step : Nat) (stop i j : USize)
    (hn : stop.toNat = n) (ha : a.size = n+step) (hs : a.size < 1073741824)
    (hi : i.toNat ≤ n) (hj : j.toNat = i.toNat+step)
    (out : Array FE2) (ho : out.size = i.toNat) : { arr : Array FE2 // arr.size = n } :=
  if lt : i < stop then
    have hl : i.toNat < stop.toNat := lt
    have il := usize_toNat_add_one i (by omega)
    have jl := usize_toNat_add_one j (by omega)
    let b := a.uget i (by omega)
    let c := a.uget j (by omega)
    windowLoop x a n step stop (i+1) (j+1) hn ha hs (by omega) (by omega)
      (out.push (b + m2B x (b+c))) (by rw [Array.size_push]; omega)
  else
    have hl : stop.toNat ≤ i.toNat := le_of_not_gt lt
    ⟨out, by omega⟩
termination_by n-i.toNat
decreasing_by omega

def windowStep (x : FE2) (n step : Nat) (a : { a : Array FE2 // a.size = n+step }) :
    { arr : Array FE2 // arr.size = n } :=
  if hs : a.val.size < 1073741824 then
    have ha := a.property
    have hn := usize_toNat_ofNat_lt n (by omega)
    have ht := usize_toNat_ofNat_lt step (by omega)
    windowLoop x a.val n step (USize.ofNat n) 0 (USize.ofNat step) hn ha hs
      (by simp) (by simpa using ht) (Array.mkEmpty n) (by simp)
  else
    ⟨Array.ofFn (fun j : Fin n =>
      let b := a.val[j.val]'(by rw [a.property]; omega)
      b + m2B x (b + a.val[j.val+step]'(by rw [a.property]; omega))), by simp⟩

-- Within the requested window both neighbors have already been computed.
-- Index the previous array directly so the inner loop never calls a closure.
def compactWindows (f : Nat → FE2) : List FE2 → (n : Nat) → Nat →
    { a : Array FE2 // a.size = n }
  | [], n, _ => ⟨Array.ofFn fun i : Fin n => f i.val, by simp⟩
  | x :: xs, n, step =>
    let a := compactWindows f xs (n+step) (2*step)
    windowStep x n step a

@[noinline] def windowReader (n : Nat) (a : { a : Array FE2 // a.size = n })
    (f : Nat → FE2) (p : List FE2) (step : Nat) : Built (Nat → FE2) :=
  ⟨fun i => if h : i < n then a.val[i]'(by rw [a.property]; exact h)
    else (foldWindows f p n step).read i⟩

def fastWindows (f : Nat → FE2) (p : List FE2) (n step : Nat) :=
  windowReader n (compactWindows f p n step) f p step

-- Keep the completed fold outside the generated per-lane closure.
@[noinline] def readWindow (base : Nat) (a : Built (Nat → FE2)) : Built (Nat → FE2) :=
  ⟨fun l => a.read (32-l-base)⟩

@[noinline] def digitWindows (u : Nat → FE2) (p : List FE2) (w : Nat → FE2)
    (base count : Nat) : Built (Nat → FE2) :=
  let a := fastWindows (fun i =>
    let j := base+i
    m2B (u (j%16)) (w (j%16+(2-j/16)))) p count 1
  readWindow base a

@[noinline] def middleWindow (a : Built (Nat → FE2)) : Built (Nat → FE2) :=
  ⟨fun i => a.read (14+i)⟩

def messageFast (v : View) (r : Row) : Built (Nat → FE2) :=
  let w := (cache 18 (fun q => dotGFArr r.pages v.streamHigh 0 (8*q) 8)).read
  let inner := digitWindows r.input.middle (v.stateLow.drop 4) w 0 19
  let outer := digitWindows r.input.digit (v.stateLow.take 4) (middleWindow inner).read 6 17
  finishMessage v r outer

def parent (v : View) (r : Row) (w : Array (FE2 × FE2)) : FE2 :=
  let factor := m2B (r.col.seg.getD 0 0) (m2B (r.page 9) (r.digit 183))
  m2B factor (sumRangeFE2 8 fun j =>
    let pair := w.getD j (0,0)
    let weight := m2B pair.1 v.d0 + m2B pair.2 v.d1
    m2B weight (m2B (v.low (181+j/4)) (v.high (1259+10*(j%4)))))

-- The normal twisted coefficient lies in the base field.
-- Keep the full product for arbitrary views.
@[inline] def laneMul (a b : FE2) :=
  if a.im = 0 then (m2UK a.re.val b).fin else m2B a b

theorem laneMul_eq (a b : FE2) : laneMul a b = m2B a b := by
  unfold laneMul
  split
  · next h =>
      rw [fin_m2UK_eq,m2B_mul]
      rcases a with ⟨ar,ai⟩
      change ai = 0 at h
      subst ai
      rfl
  · rfl

def laneCoefficient (v : View) (x y : FE2) := x + laneMul v.d1 (x+y)

-- Keep lane-independent dot products outside the specialized lane loop.
@[noinline] def laneSum (v : View) (r : Row) (top : Bool)
    (st prev msg : Nat → FE2) : FE2 :=
  sumRangeFE2 25 fun l =>
    let c := laneCoefficient v (r.col.left.getD l 0) (r.col.right.getD l 0)
    let states := st l
    let carry := if top then 0 else
      m2B (r.col.seg.getD 0 0) (prev l + if l < 17 then msg l + inputX v r l else 0)
    m2B c (states+carry)

-- Pass the completed array explicitly. Building it in the lane callback
-- repeats all eight products for every input lane.
@[noinline] def laneSumUsing (v : View) (r : Row) (top : Bool)
    (st prev msg : Nat → FE2) (s : Array (FE2 × FE2)) (bank : Array PageSums) : FE2 :=
  sumRangeFE2 25 fun l =>
    let c := laneCoefficient v (r.col.left.getD l 0) (r.col.right.getD l 0)
    let states := st l
    let carry := if top then 0 else
      m2B (r.col.seg.getD 0 0) (prev l + if l < 17 then msg l + inputWith v r s bank l else 0)
    m2B c (states+carry)

def layer (v : View) (r : Row) (top : Bool) : FE2 :=
  let st := (laneState v r top).read
  if top then laneSumUsing v r true st (fun _ => 0) (fun _ => 0) #[] #[]
  else laneSumUsing v r false st (previous v r).read (messageFast v r).read
    (splits r.input v.input) (pageBank r.input v.input)

theorem layer_spec (v : View) (r : Row) (top : Bool) :
    layer v r top = laneSum v r top (laneState v r top).read
      (if top then (fun _ => 0) else (previous v r).read)
      (if top then (fun _ => 0) else (messageFast v r).read) := by
  cases top <;> simp only [layer,laneSumUsing,laneSum,inputWith_eq,Bool.false_eq_true,↓reduceIte]

structure EndpointPair where
  bottom : Row
  top : Row
  mu : FE2
  scale : FE2
  parentWeights : Array (FE2 × FE2)

-- The upper layer reads only the state point, column and padding.
-- The first 128 weights fix bit seven to zero and sum out bits 0..6.
def upperPadding (x : List FE2) :=
  let p := x.take 8
  let page := (table (x.drop 8)).read
  if p.length = 8 then
    sumRangeFE2 4 (fun j => page (10+j)) + m2B (page 14) (eqAtFB (p.drop 7) 0)
  else tailWeight (table p).read page

def upperRow (x : List FE2) (col : LaneRow) : Row :=
  ⟨default,default,#[],#[],col,⟨default,default,#[],#[],default,#[]⟩,x,upperPadding x⟩

-- The lower layer uses the same padding polynomial as the upper layer.
-- Compute it from the page table and the last bit of the digit point.
def lowerWith (x : List FE2) (col : LaneRow) (digit : Nat → FE2) : Row :=
  let page := (table (x.drop 8)).read
  let pad := if (x.take 8).length = 8 then
    sumRangeFE2 4 (fun j => page (10+j)) + m2B (page 14) (eqAtFB ((x.take 8).drop 7) 0)
    else tailWeight digit page
  ⟨digit,page,prepareGather 256 digit,prepareGather 16 page,col,groups (x.take 8) page 128 27,x,pad⟩

def lowerRow (x : List FE2) (col : LaneRow) : Row :=
  lowerWith x col (table (x.take 8)).read

def endpointsWith (upper : List FE2 → LaneRow → Row) (r : Result)
    (lower : List FE2 → LaneRow → Row := row) : Built (Nat → EndpointPair) :=
  let sp := r.core.sp
  let cols := lookupBank (fastRows sp)
  let bottom := powerRows (sp.1.point.take 12).toArray
  let top := powerRows (sp.2.point.take 12).toArray
  let ms := powerRows #[r.core.μ]
  let ps := powerRows (sp.1.weights.extract 8 520)
  let rows : Array EndpointPair := Array.ofFn fun k : Fin 32 =>
    let p := ps.getD k.val #[]
    let pairs := Array.ofFn fun i : Fin 8 => RowSpeed.lane p (64*i.val)
    ⟨lower (bottom.getD k.val #[]).toList (cols k).1,
      upper (top.getD k.val #[]).toList (cols k).2,
      (ms.getD k.val #[]).getD 0 0,r.core.state.weights k,pairs⟩
  ⟨fun k => rows[k%32]'(by simp [rows]; omega)⟩

-- Generate the lower digit weights once and apply the same powers
-- as the underlying point. A shorter point has a shorter period.
def digitPowers (p : List FE2) :=
  let d := (table (p.take 8)).read
  powerRows (Array.ofFn fun i : Fin 256 => d i.val)

def poweredDigit (a : Array (Array FE2)) (k : Fin 32) : Built (Nat → FE2) :=
  let row := a.getD k.val #[]
  ⟨fun i => row.getD (i%256) 0⟩

def poweredLower (a : Array (Array FE2)) (k : Fin 32) (x : List FE2) (col : LaneRow) : Row :=
  lowerWith x col (poweredDigit a k).read

-- Share the stream of lower weights with the eight parent lanes.
def joinedEndpoints (r : Result) : Built (Nat → EndpointPair) :=
  let sp := r.core.sp
  let cols := RowSpeed.parentRows sp.1
  let upper := RowSpeed.upperRows sp.2
  let bottom := powerRows (sp.1.point.take 12).toArray
  let digits := digitPowers sp.1.point
  let top := powerRows (sp.2.point.take 12).toArray
  let ms := powerRows #[r.core.μ]
  let rows : Array EndpointPair := Array.ofFn fun k : Fin 32 =>
    let pair := cols.getD k.val default
    ⟨poweredLower digits k (bottom.getD k.val #[]).toList pair.1,
      upperRow (top.getD k.val #[]).toList (upper.getD k.val default),
      (ms.getD k.val #[]).getD 0 0,r.core.state.weights k,pair.2⟩
  ⟨fun k => rows[k%32]'(by simp [rows]; omega)⟩

def endpoints := endpointsWith row

def part (v : View) (e : EndpointPair) : FE2 :=
  m2B e.scale (layer v e.bottom false + parent v e.bottom e.parentWeights +
    m2B e.mu (layer v e.top true))

-- Pad the 27 source groups on both sides. A window starting at 15-d
-- collects the terms at offset d that have no carry. Each additional
-- 16 advances the destination page once. The last six windows vanish.
def pageSource (u : Groups) (i : Nat) :=
  if 15 ≤ i ∧ i < 42 then
    let v := u.pages.getD (i-15) gf0
    (⟨⟨v.re⟩,⟨v.im⟩⟩ : FE2)
  else 0

@[noinline] def collectPages (a : Built (Nat → FE2)) : Array PageSums :=
  Array.ofFn fun i : Fin 16 =>
    (a.read (15-i.val), a.read (31-i.val), if i.val ≤ 5 then 0 else a.read (47-i.val))

def windowBank (u : Groups) (p : List FE2) :=
  collectPages (fastWindows (pageSource u) p 42 1)

def windowPart (v : View) (e : EndpointPair) : FE2 :=
  let r := e.bottom
  let bot := laneSumUsing v r false (laneState v r false).read
    (previous v r).read (messageFast v r).read (splits r.input v.input)
    (windowBank r.input (v.stateLow.drop 4))
  m2B e.scale (bot + parent v r e.parentWeights + m2B e.mu (layer v e.top true))

-- All 17 input starts are even. For each adjacent pair only the low
-- bit changes. The remaining source and destination weights are shared.
def lowPairs (v : View) := prepareGather 128 (table v.stateLow.tail).read

def pairWeight (r : Row) (i : Nat) := r.digit (2*i) + r.digit (2*i+1)

structure Edges where
  head : Array GatherFactor
  tail : Array GatherFactor

-- All 17 lanes share the page and parity factors. Include the
-- unpaired last digit as a fourth tap with an even destination.
@[noinline] def edges (v : View) (r : Row) : Edges :=
  let y := v.stateLow.headD 0
  let c := 1 + r.statePoint.headD 0 + y
  let a := m2B (r.page 7) c
  let b := m2B (r.page 9) c
  let last := m2B (m2B (r.page 9) (r.digit 182)) (1+y)
  ⟨prepareGather 5 (fun i => m2B a (pairWeight r (123+i))),
   prepareGather 4 (fun i => if i < 3 then m2B b (pairWeight r (88+i)) else last)⟩

def firstEdge (v : View) (e : Edges) (d : Array GatherFactor) (base : Nat) :=
  m2B (v.high (base/256)) (dotGFArr e.head d 0 (base%256/2) 5)

def lastEdge (v : View) (e : Edges) (d : Array GatherFactor) (base : Nat) :=
  m2B (v.high (base/256)) (dotGFArr e.tail d 0 (base%256/2) 4)

@[noinline] def edgeInput (v : View) (r : Row) (d : Array GatherFactor) (e : Edges)
    (s : Array (FE2 × FE2)) (bank : Array PageSums) (l : Nat) :=
  if r.statePoint.isEmpty || 17 ≤ l then inputWith v r s bank l else
    let base := 573842+450*l
    let lo := (base+10)%16
    let hi := (base+10)/16
    let ab := s.getD (lo/2) (0,0)
    let a := m2B ab.1 (pageRead bank v.high hi)
    let mid := if lo = 0 then a else a + m2B ab.2 (pageRead bank v.high (hi+1))
    firstEdge v e d base + mid + lastEdge v e d (base+442)

@[noinline] def edgeSum (v : View) (r : Row) (st prev msg inp : Nat → FE2) :=
  sumRangeFE2 25 fun l =>
    let c := laneCoefficient v (r.col.left.getD l 0) (r.col.right.getD l 0)
    let carry := m2B (r.col.seg.getD 0 0) (prev l + if l < 17 then msg l + inp l else 0)
    m2B c (st l + carry)

-- For each lower lane the first 25 entries of laneCore represent the
-- state. The remaining five encode positions 625 + 5*l through 629 + 5*l.
-- These are exactly the ten previous-output tiles after pairing by parity.
def priorPair (v : View) (f : Nat → FE2) (i : Nat) :=
  m2B (f (2*i)) (v.stateTop 0) + m2B (f (2*i+1)) (v.stateTop 1)

@[noinline] def bottomState (v : View) (r : Row) : Built (Nat → FE2) :=
  let w := (cache 5 (stateWeightsBuilt v r).read).read
  let f := (priorTiles v r).read
  let a := prepareGather 30 fun i =>
    if i < 25 then m2B (r.col.seg.getD (i/5+1) 0) (w (i%5))
    else m2B (r.col.seg.getD 0 0) (priorPair v f (i-25))
  laneReader (Kernel.columns a) v.laneCore 30

@[noinline] def bottomSum (v : View) (r : Row) (st msg inp : Nat → FE2) :=
  sumRangeFE2 25 fun l =>
    let c := laneCoefficient v (r.col.left.getD l 0) (r.col.right.getD l 0)
    let carry := if l < 17 then m2B (r.col.seg.getD 0 0) (msg l + inp l) else 0
    m2B c (st l + carry)

-- The eight parent positions depend only on the twist and equation.
-- Reuse them across the 32 endpoint pairs.
@[noinline] def parentPositions (v : View) :=
  cache 8 fun j => m2B (v.low (181+j/4)) (v.high (1259+10*(j%4)))

def parentAt (v : View) (pos : Built (Nat → FE2)) (r : Row) (w : Array (FE2 × FE2)) : FE2 :=
  let factor := m2B (r.col.seg.getD 0 0) (m2B (r.page 9) (r.digit 183))
  m2B factor (sumRangeFE2 8 fun j =>
    let pair := w.getD j (0,0)
    m2B (laneCoefficient v pair.1 pair.2) (pos.read j))

def edgePart (v : View) (pos : Built (Nat → FE2)) (d : Array GatherFactor) (e : EndpointPair) : FE2 :=
  let r := e.bottom
  let inp := edgeInput v r d (edges v r) (splits r.input v.input) (windowBank r.input (v.stateLow.drop 4))
  let bot := bottomSum v r (bottomState v r).read (messageFast v r).read inp
  m2B e.scale (bot + parentAt v pos r e.parentWeights + m2B e.mu (layer v e.top true))

end Sponge

def sponge : Project := fun r eq =>
  let es := (Sponge.endpoints r).read
  BEEP.sumFour (fun t =>
    let v := Sponge.make eq t
    FaceTwist.applyTwist ((4-t)%4) (sumRangeFE2 32 fun k => Sponge.part v (es k)))
    eq.lambda dualCoordinates.2.2

end Trial.Entry.Capture

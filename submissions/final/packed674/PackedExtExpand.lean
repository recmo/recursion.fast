import PackedExtTransform
import PackedEligibility

-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis.Zero
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Samples (inc inc_sem)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Clear a contiguous scratch span before accumulating a conversion stage. -/
def clearStart (p n : Nat) : XIR := .blk [
  .const 32 0,.const 33 (toWord p),.const 34 (toWord n)]
def clearBody : XIR := .seq (.store 33 32) (inc 33)
def clearTarget (p n : Nat) : XIR :=
  .seq (clearStart p n) (.loopK 35 34 (toWord n) clearBody)

theorem clearTarget_static (p n : Nat) (hb : n < 2^64) :
    WF (clearTarget p n) ∧ NoLoopT (clearTarget p n) ∧ hasOut (clearTarget p n) = false ∧
    sizeIR (clearTarget p n) = 24 ∧ (∀ t, cost (clearTarget p n) t = 14+9*n) ∧
    ∀ z, 35 < z → ¬ Writes (clearTarget p n) z := by
  simp [clearTarget,clearStart,clearBody,inc,WF,Writes,Prim.dst,regs,cTmp,NoLoopT,hasOut,
    sizeIR,cost,blkSteps,toNat_toWord hb]
  constructor
  · omega
  · intro z hz; omega

structure Clearing (p : Nat) (M : Mem) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  zero : rd s.M 32 = 0
  ptr : rd s.M 33 = toWord (p+j)
  written : ∀ i < j, rd s.M (p+i) = 0
  keep : ∀ z, 35 < z → (z < p ∨ p+j ≤ z) → rd s.M z = rd M z

theorem clear_entry (p n : Nat) (M : Mem) (t : St) (ht : Inv t.M) (hz : t.M.size = M.size)
    (ha : rd t.M 32 = 0) (hb : rd t.M 33 = toWord p)
    (hf : ∀ z, 35 < z → rd t.M z = rd M z) :
    Clearing p M 0 ⟨entryK 35 34 (toWord n) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide)]; exact ha
  · rw [entryK_frame _ (by decide) (by decide)]; exact hb
  · intro z h _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hf z h

theorem clear_start (p n : Nat) (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I (clearStart p n) s
    Inv t.M ∧ rd t.M 34 = toWord n ∧
    Clearing p s.M 0 ⟨entryK 35 34 (toWord n) t.M,t.o⟩ := by
  let t := semXIR I (clearStart p n) s
  have ht : Inv t.M := inv_sem I (by simp [clearStart,WF,Prim.dst]) hs
  have he : rd t.M 32 = 0 ∧ rd t.M 33 = toWord p ∧
      rd t.M 34 = toWord n ∧ ∀ z, 35 < z → rd t.M z = rd s.M z := by
    unfold t clearStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z h
    simp [show z ≠ 32 by omega,show z ≠ 33 by omega,show z ≠ 34 by omega]
  exact ⟨ht,he.2.2.1,clear_entry p n s.M t ht (size_sem I (clearStart p n) s)
    he.1 he.2.1 he.2.2.2⟩

theorem clear_step (p n : Nat) (hl : regs ≤ p) (hb : p+n ≤ XB.mem6B) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (j : Nat) (s : St) (hj : j < n) (h : Clearing p M j s) :
    Clearing p M (j+1) (decS 35 (semXIR I clearBody s)) := by
  have hh : XB.mem6B < 2^64 := by decide
  have size := h.size
  let a := semXIR I (.store 33 32) s
  obtain ⟨ea,fa,ia⟩ := store_sem I s h.inv (v := 32) (by decide) (by decide) h.ptr
    (Nat.le_add_right_of_le hl) (by omega) (by omega)
  unfold regs at hl
  obtain ⟨it,et,ft⟩ := inc_sem I a ia (by decide) (by decide)
    ((fa 33 (by omega) (by decide)).trans h.ptr)
  let t := decS 35 (semXIR I (inc 33) a)
  have keep (z : Nat) (hr : 35 < z) : rd t.M z = rd a.M z :=
    (rd_decS (by omega) _).trans (ft z (by omega))
  have same (z : Nat) (hr : 35 < z) (ne : z ≠ p+j) : rd t.M z = rd s.M z :=
    (keep z hr).trans (fa z ne (by unfold cTmp; omega))
  rw [clearBody,semXIR_seq]
  refine ⟨inv_decS it (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),ft _ (by decide),fa _ (by omega) (by decide),h.zero]
  · rw [rd_decS (by decide),et,Nat.add_assoc]
  · intro i hi
    by_cases eq : i = j
    · subst i; exact (keep _ (by omega)).trans (ea.trans h.zero)
    · exact (same _ (by omega) (by omega)).trans (h.written i (by omega))
  · intro z hr ho
    exact (same z hr (by omega)).trans (h.keep z hr (by omega))

theorem clearTarget_words (p n : Nat) (hl : regs ≤ p) (he : p+n ≤ XB.mem6B) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) : Clearing p s.M (n) (semXIR I (clearTarget p n) s) := by
  obtain ⟨ht,hn,h0⟩ := clear_start p n I s hs
  have hb : n < 2^64 := by
    have : XB.mem6B < 2^64 := by decide
    omega
  exact loopK_run I (c := 35) (n := 34) clearBody (Clearing p s.M)
    _ ht (by decide) (by decide) (by decide) hn hb h0 (clear_step p n hl he I s.M hz)

end Lvm6.Balanced.Basis.Zero
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Subfield32.Whir
open Finset Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- The factor used to normalize the degree 2^v subspace polynomial. -/
def root (v : Nat) : K := vanishingAt v (basisVec v)

theorem root_ne {v : Nat} (hv : v < 64) : root v ≠ 0 :=
  vanishingAt_basisVec_ne_zero hv

/-- The two contributions in the next row of the triangular coefficient
table come from scaling and squaring the preceding row. -/
def weight : Nat → Nat → K
  | 0, d => if d = 0 then 1 else 0
  | v+1, d => weight v d * root v + if d = 0 then 0 else (weight v (d-1))^2

theorem weight_above (v d : Nat) (h : v < d) : weight v d = 0 := by
  induction v generalizing d with
  | zero => simp [weight,show d ≠ 0 by omega]
  | succ v ih =>
    rw [weight,ih d (by omega),ih (d-1) (by omega)]
    simp

theorem weight_top (v : Nat) : weight v v = 1 := by
  induction v with
  | zero => simp [weight]
  | succ v ih => simp [weight,weight_above v (v+1) (by omega),ih]

theorem vanishing_sparse (v : Nat) :
    vanishing v = ∑ d ∈ Finset.range (v+1), C (weight v d) * X^(2^d) := by
  induction v with
  | zero => simp [vanishing_zero,weight]
  | succ v ih =>
    have sq : (vanishing v)^2 =
        ∑ d ∈ Finset.range (v+1+1),
          C (if d = 0 then 0 else (weight v (d-1))^2) * X^(2^d) := by
      rw [Finset.sum_range_succ',← frobenius_def 2,ih,map_sum]
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,map_zero,zero_mul,add_zero]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [frobenius_def,mul_pow,← map_pow,← pow_mul,pow_succ (2 : Nat) d]
    have scale : vanishing v * C (root v) =
        ∑ d ∈ Finset.range (v+1+1), C (weight v d * root v) * X^(2^d) := by
      rw [Finset.sum_range_succ,weight_above v (v+1) (by omega),zero_mul,map_zero,zero_mul,add_zero,
        ih,Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul,mul_right_comm]
    rw [vanishing_succ,mul_add,← pow_two,sq,show vanishingAt v (basisVec v) = root v from rfl,
      scale,add_comm,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [weight,map_add,add_mul]

/-- At each merge the scaled row is shared by the real and imaginary limbs. -/
def factor (v d : Nat) : K := weight v d * (root v)⁻¹

theorem normalized_sparse (v : Nat) :
    normVanishing v = ∑ d ∈ Finset.range (v+1), C (factor v d) * X^(2^d) := by
  rw [normVanishing,vanishing_sparse,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [factor,map_mul,← mul_assoc,mul_comm (C (vanishingAt v (basisVec v))⁻¹)]
  rfl

/-- A finite block of normalized coefficients in ascending order. -/
def message (n : Nat) (a : Nat → E2) : E2[X] :=
  ∑ i ∈ Finset.range n, C (a i) * (novel i).map (algebraMap K E2)

theorem message_lt {n : Nat} (hn : 0 < n) (hb : n ≤ 2^64) (a : Nat → E2) :
    (message n a).natDegree < n := by
  have he : (message n a).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have h := Finset.mem_range.mp hi
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_map,natDegree_novel (h.trans_le hb)]; omega)
  omega

theorem message_join {v : Nat} (hv : v < 64) (a : Nat → E2) :
    message (2^(v+1)) a = message (2^v) a +
      message (2^v) (fun i => a (2^v+i)) * (normVanishing v).map (algebraMap K E2) := by
  unfold message
  rw [pow_succ,mul_two,Finset.sum_range_add,Finset.sum_mul]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Lvm6.Subfield32.X.novel_two_pow_add hv (Finset.mem_range.mp hi),Polynomial.map_mul,mul_assoc]

/-- At stage v both input windows have length 2^v. A shifted high
coefficient is used only when its index lies inside that window. -/
def merge (v : Nat) (lo hi : Nat → E2) (t : Nat) : E2 :=
  (if t < 2^v then lo t else 0) +
    ∑ d ∈ Finset.range (v+1), if 2^d ≤ t ∧ t-2^d < 2^v then
      hi (t-2^d) * algebraMap K E2 (factor v d) else 0

theorem merge_coeff {v : Nat} (L H : E2[X]) (hl : L.natDegree < 2^v)
    (hh : H.natDegree < 2^v) (t : Nat) :
    (L + H * (normVanishing v).map (algebraMap K E2)).coeff t =
      merge v L.coeff H.coeff t := by
  rw [normalized_sparse,Polynomial.map_sum,Finset.mul_sum,coeff_add,finsetSum_coeff,merge]
  refine congrArg₂ (· + ·) ?_ ?_
  · split
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,← mul_assoc,
      coeff_mul_X_pow']
    by_cases h : 2^d ≤ t
    · rw [ite_eq_left h,coeff_mul_C]
      by_cases he : t-2^d < 2^v
      · rw [ite_eq_left ⟨h,he⟩]
      · rw [ite_eq_right (by simp [he]),coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
    · rw [ite_eq_right h,ite_eq_right (by simp [h])]

def forward : Nat → (Nat → E2) → Nat → E2
  | 0, a, t => if t = 0 then a 0 else 0
  | v+1, a, t => merge v (forward v a) (forward v (fun i => a (2^v+i))) t

theorem forward_coeff {v : Nat} (hv : v ≤ 64) (a : Nat → E2) (t : Nat) :
    forward v a t = (message (2^v) a).coeff t := by
  induction v generalizing a t with
  | zero => simp [forward,message,novel,coeff_C]
  | succ v ih =>
    have hv' : v < 64 := by omega
    have hb : 2^v ≤ 2^64 := Nat.pow_le_pow_right (by decide) hv'.le
    rw [forward,message_join hv',merge_coeff _ _ (message_lt (by positivity) hb _)
      (message_lt (by positivity) hb _)]
    rw [show forward v a = (message (2^v) a).coeff from funext (ih hv'.le a),
      show forward v (fun i => a (2^v+i)) = (message (2^v) (fun i => a (2^v+i))).coeff
        from funext (ih hv'.le _)]

/-- A merge only needs base-field multiplication, with the same weight
for the two limbs of each extension coefficient. -/
theorem merge_limb (v : Nat) (lo hi : Nat → E2) (t : Nat) (k : Nat) :
    Samples.project 1 k (merge v lo hi t) =
      (if t < 2^v then Samples.project 1 k (lo t) else 0) +
      ∑ d ∈ Finset.range (v+1), if 2^d ≤ t ∧ t-2^d < 2^v then
        Samples.project 1 k (hi (t-2^d)) * factor v d else 0 := by
  rw [merge,map_add,map_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · split <;> simp
  · refine Finset.sum_congr rfl fun d _ => ?_
    split <;> simp [Samples.project_linear]

/-- Pad only to the next power of two. No element past the end of the
actual normalized coefficient vector is read. -/
def pad (n : Nat) (a : Nat → E2) (j : Nat) := if j < n then a j else 0

theorem message_pad {n m : Nat} (h : n ≤ m) (a : Nat → E2) :
    message m (pad n a) = message n a := by
  unfold message
  calc
    _ = ∑ i ∈ Finset.range n, C (pad n a i) * (novel i).map (algebraMap K E2) := by
      symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro i _ hi
      simp [pad,show ¬i < n from fun h' => hi (Finset.mem_range.mpr h')]
    _ = _ := Finset.sum_congr rfl fun i hi => by rw [pad,ite_eq_left (Finset.mem_range.mp hi)]

def stages (l : Fin 3) := bits l + 1
theorem stages_bound (l : Fin 3) :
    stages l ≤ 17 ∧ 0 < RowFold.terms l ∧ RowFold.terms l ≤ 2^stages l ∧
    RowFold.terms l = dim l + RowFold.rounds l + (if l = 0 then 2 else 0) := by
  fin_cases l <;> decide

def expanded (l : Fin 3) (a : Nat → E2) : Nat → E2 :=
  forward (stages l) (pad (RowFold.terms l) a)

theorem expanded_coeff (l : Fin 3) (a : Nat → E2) (t : Nat) :
    expanded l a t = (message (RowFold.terms l) a).coeff t := by
  obtain ⟨hl,_,hb,_⟩ := stages_bound l
  rw [expanded,forward_coeff (by omega),message_pad hb]

theorem expanded_degree (l : Fin 3) (a : Nat → E2) :
    (message (RowFold.terms l) a).natDegree < RowFold.terms l := by
  obtain ⟨hl,hp,hb,_⟩ := stages_bound l
  exact message_lt hp (hb.trans (Nat.pow_le_pow_right (by decide) (by omega))) a

theorem expanded_tail (l : Fin 3) (a : Nat → E2) {t : Nat} (ht : RowFold.terms l ≤ t) :
    expanded l a t = 0 := by
  rw [expanded_coeff,coeff_eq_zero_of_natDegree_lt ((expanded_degree l a).trans_le ht)]

/-- Reverse the retained monomial coefficients to feed the Horner evaluator. -/
theorem expanded_table (l : Fin 3) (a : Nat → E2) (M : Mem)
    (h : ∀ j < RowFold.terms l, rdE2 M (RowFold.coeffBase+2*j) =
      expanded l a (RowFold.terms l-1-j)) :
    RowFold.Table l (message (RowFold.terms l) a) M :=
  ⟨expanded_degree l a,fun j hj => (h j hj).trans (expanded_coeff l a _)⟩

end
end Lvm6.Balanced.Basis

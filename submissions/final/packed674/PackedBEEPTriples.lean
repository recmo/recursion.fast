import PackedBEEPIncidence

-- Adapted from the #901 BEEP proofs (3d5149f), using the packed verifier sample.
namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m d : Nat}

/-- Each slot is sampled independently. Repeated probe values are allowed. -/
def probeZeros (k : Nat) (P : Tup E2 m) : Finset (Fin k → Probe m) :=
  Fintype.piFinset fun _ => tensorZeros P

theorem mem_probeZeros {k : Nat} {P : Tup E2 m} {z : Fin k → Probe m} :
    z ∈ probeZeros k P ↔ ∀ i, probeValue P (z i) = 0 := by
  simp only [probeZeros,Fintype.mem_piFinset,tensorZeros,mem_filter,mem_univ,true_and]

theorem probe_power (k : Nat) (P : Tup E2 m) (deg : DegLE (d+1) P) (nz : P ≠ 0) :
    (probeZeros k P).card ≤ ((d+1+m) * Fintype.card E2 ^ m)^k := by
  rw [probeZeros,Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left (tensor_bound P deg nz) k

/-- Cross-multiplied probability bound, including the empty sequence. -/
theorem probe_power_rate (k : Nat) (P : Tup E2 m) (deg : DegLE (d+1) P) (nz : P ≠ 0) :
    (probeZeros k P).card * Fintype.card E2 ^ k ≤
      (d+1+m)^k * Fintype.card (Fin k → Probe m) := by
  refine (Nat.mul_le_mul_right _ (probe_power k P deg nz)).trans_eq ?_
  rw [Fintype.card_fun,Fintype.card_fin,probe_card,pow_succ,
    ← mul_pow,← mul_pow,mul_assoc]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat}

def scalar (a : E2 × E2) (z : E2) : E2 := a.1 + a.2 * z

def reconSites (dom : Fin n ↪ E2) (a b : E2 × E2) : Finset (Fin n) :=
  univ.filter fun i => scalar a (dom i) ≠ scalar b (dom i)

/-- Distinct affine challenges have at most one singular column. -/
theorem recon_large (dom : Fin n ↪ E2) (a b : E2 × E2) (ne : a ≠ b) :
    n - 1 ≤ (reconSites dom a b).card := by
  have small : (univ \ reconSites dom a b).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    have same (k : Fin n) (hk : k ∈ univ \ reconSites dom a b) :
        a.1 + a.2 * dom k = b.1 + b.2 * dom k := by
      by_contra he
      exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
    have si := same i hi
    have sj := same j hj
    by_contra h
    have zero : (a.2 - b.2) * (dom i - dom j) = 0 := by linear_combination si - sj
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right
      (sub_ne_zero.mpr (fun z => h (dom.injective z))))
    rw [eq] at si
    exact ne (Prod.ext (add_right_cancel si) eq)
  have total := card_sdiff_add_card_eq_card (subset_univ (reconSites dom a b))
  rw [card_univ,Fintype.card_fin] at total
  omega

def reconSlope (dom : Fin n ↪ E2) (a b : E2 × E2) (P Q : Tup E2 m) : Wd E2 n m :=
  fun j i => ((P j).eval (dom i) - (Q j).eval (dom i)) / (scalar a (dom i) - scalar b (dom i))

/-- The two folded values determine both halves on reconSites. The value
of the word on a singular column is immaterial. -/
def reconWord (dom : Fin n ↪ E2) (a b : E2 × E2) (P Q : Tup E2 m) : Wd E2 n (m+1) :=
  fun v i =>
    let f := reconSlope dom a b P Q (Fin.tail v) i
    if v 0 then (P (Fin.tail v)).eval (dom i) - scalar a (dom i) * f else f

theorem recon_left (dom : Fin n ↪ E2) (a b : E2 × E2) (P Q : Tup E2 m) :
    reconSites dom a b ⊆ agree dom P (foldQ dom a.1 a.2 (reconWord dom a b P Q)) := by
  intro i _
  apply (mem_agree _ _ _ _).mpr
  intro j
  simp [foldQ,reconWord,scalar]

theorem recon_right (dom : Fin n ↪ E2) (a b : E2 × E2) (P Q : Tup E2 m) :
    reconSites dom a b ⊆ agree dom Q (foldQ dom b.1 b.2 (reconWord dom a b P Q)) := by
  intro i hi
  apply (mem_agree _ _ _ _).mpr
  intro j
  have ne : scalar a (dom i) - scalar b (dom i) ≠ 0 :=
    sub_ne_zero.mpr (mem_filter.mp hi).2
  have eq : reconSlope dom a b P Q j i * (scalar a (dom i) - scalar b (dom i)) =
      (P j).eval (dom i) - (Q j).eval (dom i) := div_mul_cancel₀ _ ne
  simp [foldQ,reconWord,scalar]
  unfold scalar at eq
  linear_combination eq

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m d : Nat}

/-- The cross product of the three folded equations, with the second
challenge as origin. It contains neither the live targets nor the advice. -/
def triplePoly (a b c : E2 × E2) (P Q R : Tup E2 m) : Tup E2 m :=
  fun j => (lin a.1 a.2 - lin b.1 b.2) * (R j - Q j) -
    (lin c.1 c.2 - lin b.1 b.2) * (P j - Q j)

theorem triple_degree (a b c : E2 × E2) {P Q R : Tup E2 m}
    (hp : DegLE d P) (hq : DegLE d Q) (hr : DegLE d R) :
    DegLE (d+1) (triplePoly a b c P Q R) := by
  have ld (t : E2 × E2) : (lin t.1 t.2).natDegree ≤ 1 := by
    unfold lin
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  intro j
  have term (t : E2 × E2) (U : Tup E2 m) (hu : DegLE d U) :
      ((lin t.1 t.2 - lin b.1 b.2) * (U j - Q j)).natDegree ≤ d+1 := by
    rw [Nat.add_comm d]
    exact natDegree_mul_le.trans (Nat.add_le_add
      ((natDegree_sub_le _ _).trans (max_le (ld t) (ld b)))
      ((natDegree_sub_le _ _).trans (max_le (hu j) (hq j))))
  exact (natDegree_sub_le _ _).trans (max_le (term a R hr) (term c P hp))

theorem sample_lin (s : Sample E2 (Fin m → Bool)) (t : E2 × E2) (U : Tup E2 m) :
    s.read (fun j => lin t.1 t.2 * U j) = (t.1 + t.2 * s.z) * s.read U := by
  have h := map_fold s.read 0 U t.1 t.2
  rw [s.shift,map_zero,zero_add] at h
  simp only [Pi.zero_apply,zero_add] at h
  rw [h]
  ring

/-- All three equations use the same target, input coordinate and advice.
Eliminating them works even for a repeated scalar at the sample point. -/
theorem triple_read (s : Sample E2 (Fin m → Bool)) (a b c : E2 × E2)
    (P Q R : Tup E2 m)
    (hp : s.read P = s.target + (a.1 + a.2 * s.z - s.u) * s.advice)
    (hq : s.read Q = s.target + (b.1 + b.2 * s.z - s.u) * s.advice)
    (hr : s.read R = s.target + (c.1 + c.2 * s.z - s.u) * s.advice) :
    s.read (triplePoly a b c P Q R) = 0 := by
  let mul (t : E2 × E2) (U : Tup E2 m) : Tup E2 m := fun j => lin t.1 t.2 * U j
  have eq : triplePoly a b c P Q R =
      (mul a (R-Q) - mul b (R-Q)) - (mul c (P-Q) - mul b (P-Q)) := by
    funext j
    simp only [triplePoly,mul,Pi.sub_apply,sub_mul]
  rw [eq,map_sub,map_sub,map_sub]
  unfold mul
  rw [sample_lin s a (R-Q),sample_lin s b (R-Q),sample_lin s c (P-Q),
    sample_lin s b (P-Q),map_sub,map_sub,hp,hq,hr]
  ring

variable {a b c : E2 × E2} {P Q R : Tup E2 m} {cs : List Check} {advice : Nat → FE2}

theorem triple_zero (hp : Updated (sampleAt m cs advice) a P)
    (hq : Updated (sampleAt m cs advice) b Q) (hr : Updated (sampleAt m cs advice) c R)
    (j : LiveIndex cs) :
    tensor j.val.1.z.toE2 (axes m j.val.1.weights.tail) (triplePoly a b c P Q R) = 0 :=
  triple_read (sampleAt m cs advice j) a b c P Q R (hp j) (hq j) (hr j)

theorem triple_zero_mem (hp : Updated (sampleAt m cs advice) a P)
    (hq : Updated (sampleAt m cs advice) b Q) (hr : Updated (sampleAt m cs advice) c R)
    (j : LiveIndex cs) :
    (j.val.1.z.toE2,axes m j.val.1.weights.tail) ∈ tensorZeros (triplePoly a b c P Q R) :=
  mem_filter.mpr ⟨mem_univ _,triple_zero hp hq hr j⟩

theorem triple_zero_count (hp : DegLE d P) (hq : DegLE d Q) (hr : DegLE d R)
    (nz : triplePoly a b c P Q R ≠ 0) :
    (tensorZeros (triplePoly a b c P Q R)).card ≤ (d+1+m) * Fintype.card E2 ^ m :=
  tensor_bound _ (triple_degree a b c hp hq hr) nz

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)

abbrev ChallengePair := E2 × E2

theorem recon_third (a b c : ChallengePair) (P Q R : Tup E2 m)
    (zero : triplePoly a b c P Q R = 0) :
    reconSites dom a b ⊆ agree dom R (foldQ dom c.1 c.2 (reconWord dom a b P Q)) := by
  intro i hi
  have ne : a.1 + a.2 * dom i ≠ b.1 + b.2 * dom i := (mem_filter.mp hi).2
  apply (mem_agree _ _ _ _).mpr
  intro j
  have hp := (mem_agree _ _ _ _).mp (recon_left dom a b P Q hi) j
  have hq := (mem_agree _ _ _ _).mp (recon_right dom a b P Q hi) j
  have h := congrArg (fun T : Tup E2 m => (T j).eval (dom i)) zero
  simp only [triplePoly,eval_sub,eval_mul,eval_lin,Pi.zero_apply,eval_zero] at h
  unfold foldQ at hp hq ⊢
  rw [hp,hq] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a.1 + a.2 * dom i - (b.1 + b.2 * dom i)) * _ = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr ne)
  linear_combination h

def collinear (S : Finset ChallengePair) (pick : ChallengePair → Tup E2 m)
    (a b : ChallengePair) : Finset ChallengePair :=
  S.filter fun c => triplePoly a b c (pick a) (pick b) (pick c) = 0

theorem collinear_ends (S : Finset ChallengePair) (pick : ChallengePair → Tup E2 m)
    (a : ChallengePair) (ha : a ∈ S) (b : ChallengePair) (hb : b ∈ S) :
    a ∈ collinear S pick a b ∧ b ∈ collinear S pick a b := by
  constructor
  · refine mem_filter.mpr ⟨ha,?_⟩
    funext j
    simp [triplePoly]
  · refine mem_filter.mpr ⟨hb,?_⟩
    funext j
    simp [triplePoly]

variable (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData)

theorem loss_triples (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (pick : ChallengePair → Tup E2 m)
    (picked : ∀ t ∈ roundLoss dom Q W σ A d B r, Pretends dom Q W σ A d B r t (pick t)) :
    let S := roundLoss dom Q W σ A d B r
    S.card * (S.card-1) * (S.card-2 * Fintype.card E2) ≤
      (outsideTriples S (collinear S pick)).card := by
  intro S
  apply triple_lower
  intro a ha b _ ne
  have hv := (loss_witness dom Q W σ A d B r ha).1
  refine partial_word dom Q W σ A d B r (reconWord dom a b (pick a) (pick b))
    (reconSites dom a b) _ ((show d+2 ≤ n-1 by omega).trans (recon_large dom a b ne)) size hv ?_
  intro c hc
  obtain ⟨mem,zero⟩ := mem_filter.mp hc
  exact ⟨pick c,picked c mem,recon_third dom _ _ _ _ _ _ zero⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)

abbrev TripleKey := ChallengePair × ChallengePair × ChallengePair
abbrev ProbeVector (m k : Nat) := Fin k → Probe m

variable (Q : Wd E2 n (m+1)) (A d : Nat)

def foldList (a : ChallengePair) : Finset (Tup E2 m) :=
  tupleList dom (foldQ dom a.1 a.2 Q) A d

def messages (t : TripleKey) : Finset (Tup E2 m × Tup E2 m × Tup E2 m) :=
  foldList dom Q A d t.1 ×ˢ foldList dom Q A d t.2.1 ×ˢ foldList dom Q A d t.2.2

def obstruction (t : TripleKey) (p : Tup E2 m × Tup E2 m × Tup E2 m) :=
  triplePoly t.1 t.2.1 t.2.2 p.1 p.2.1 p.2.2

def tripleSeeds (k : Nat) (t : TripleKey) : Finset (ProbeVector m k) :=
  ((messages dom Q A d t).filter fun p => obstruction t p ≠ 0).biUnion fun p =>
    probeZeros k (obstruction t p)

theorem triple_upper (k L : Nat) (t : TripleKey)
    (cap : ∀ a, (foldList dom Q A d a).card ≤ L) :
    (tripleSeeds dom Q A d k t).card ≤
      L^3 * ((d+1+m) * Fintype.card E2 ^ m)^k := by
  have count : (messages dom Q A d t).card ≤ L^3 := by
    rw [messages,card_product,card_product,show L^3 = L*(L*L) by ring]
    exact Nat.mul_le_mul (cap _) (Nat.mul_le_mul (cap _) (cap _))
  refine le_trans (card_biUnion_le_card_mul _ _ _ ?_)
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans count))
  intro p hp
  obtain ⟨mem,nz⟩ := mem_filter.mp hp
  rw [messages,mem_product,mem_product] at mem
  apply probe_power k _ _ nz
  exact triple_degree _ _ _ ((mem_tupleList _ _ _ _ _).mp mem.1).1
    ((mem_tupleList _ _ _ _ _).mp mem.2.1).1 ((mem_tupleList _ _ _ _ _).mp mem.2.2).1

def readAt (r : RoundData) (z : Probe m) : Prop :=
  ∃ j : LiveIndex r.cs, z = (j.val.1.z.toE2,axes m j.val.1.weights.tail)

theorem hits_seeds {k : Nat} {W : Tup E2 (m+1) →ₗ[E2] E2} {σ : E2}
    {B : Tup E2 (m+1) → Prop} {r : RoundData}
    {a b c : ChallengePair} {P R T : Tup E2 m} {z : ProbeVector m k}
    (probes : ∀ i, readAt r (z i))
    (p : Pretends dom Q W σ A d B r a P) (q : Pretends dom Q W σ A d B r b R)
    (s : Pretends dom Q W σ A d B r c T) (nz : triplePoly a b c P R T ≠ 0) :
    z ∈ tripleSeeds dom Q A d k (a,b,c) := by
  refine mem_biUnion.mpr ⟨(P,R,T),mem_filter.mpr ⟨?_,nz⟩,mem_probeZeros.mpr ?_⟩
  · rw [messages,mem_product,mem_product]
    exact ⟨(mem_tupleList _ _ _ _ _).mpr ⟨p.1,p.2.1⟩,
      (mem_tupleList _ _ _ _ _).mpr ⟨q.1,q.2.1⟩,(mem_tupleList _ _ _ _ _).mpr ⟨s.1,s.2.1⟩⟩
  intro i
  obtain ⟨j,hj⟩ := probes i
  rw [hj]
  exact triple_zero p.2.2.1.2 q.2.2.1.2 s.2.2.1.2 j

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)

variable (Q : Wd E2 n (m+1)) (A d : Nat) {k : Nat}

/-- All claims, live targets, advice, predicates and weights can depend
on the probes. The word and both cutoffs are fixed before sampling. -/
def UnsafeSeed (t : Nat) (z : ProbeVector m k) : Prop :=
  ∃ (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2) (B : Tup E2 (m+1) → Prop) (r : RoundData),
    (∀ i, readAt r (z i)) ∧ t ≤ (roundLoss dom Q W σ A d B r).card

def incident (z : ProbeVector m k) : Finset TripleKey :=
  (distinctThree univ).filter fun u => z ∈ tripleSeeds dom Q A d k u

def tripleFloor (t : Nat) := t * (t-1) * (t-2 * Fintype.card E2)

theorem risky_lower (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    {t : Nat} {z : ProbeVector m k} (h : UnsafeSeed dom Q A d t z) :
    tripleFloor t ≤ (incident dom Q A d z).card := by
  obtain ⟨W,σ,B,r,probes,ht⟩ := h
  let S := roundLoss dom Q W σ A d B r
  have witnesses : ∀ a ∈ S, ∃ P, Pretends dom Q W σ A d B r a P :=
    fun a ha => (loss_witness dom Q W σ A d B r ha).2
  choose! pick picked using witnesses
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul ht (Nat.sub_le_sub_right ht 1))
    (Nat.sub_le_sub_right ht _)) ((loss_triples dom Q W σ A d B r big size pick picked).trans
      (card_le_card ?_))
  rintro ⟨a,b,c⟩ hx
  have ends := fun a ha b hb (_ : a ≠ b) => collinear_ends S pick a ha b hb
  have ne := outside_distinct ends hx
  obtain ⟨⟨ha,hb,hc⟩,_,out⟩ := mem_outsideTriples.mp hx
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,ne⟩,?_⟩
  exact hits_seeds dom Q A d probes (picked a ha) (picked b hb) (picked c hc)
    (fun zero => out (mem_filter.mpr ⟨hc,zero⟩))

def riskySeeds (t k : Nat) : Finset (ProbeVector m k) :=
  univ.filter (UnsafeSeed dom Q A d t)

def tripleCount (q : Nat) := q^2 * (q^2-1) * (q^2-2)

theorem risky_count (t k L : Nat) (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (cap : ∀ a, (foldList dom Q A d a).card ≤ L) :
    (riskySeeds dom Q A d t k).card * tripleFloor t ≤
      tripleCount (Fintype.card E2) * (L^3 * ((d+1+m) * Fintype.card E2 ^ m)^k) := by
  have eq : tripleCount (Fintype.card E2) =
      (distinctThree (univ : Finset ChallengePair)).card := by
    rw [distinct_three_card,card_univ,Fintype.card_prod,tripleCount,sq]
  rw [eq]
  apply incidence_bound _ _ (incident dom Q A d)
  · intro z _ u hu
    exact (mem_filter.mp hu).1
  · intro z hz
    exact risky_lower dom Q A d big size (mem_filter.mp hz).2
  · intro u _
    refine le_trans (card_le_card ?_) (triple_upper dom Q A d k L u cap)
    intro z hz
    exact (mem_filter.mp (mem_filter.mp hz).2).2

end
end Lvm6.Balanced.Adaptive

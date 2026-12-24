import RSOccupancy

/- Adapted from the finite dual and band cover in Solution.lean. Both grid
   estimates use the original gridWeighted_le, with different affine scores. -/
namespace Lvm6.Balanced.Adaptive.DensePrefix.Guess
open Finset
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
noncomputable section

def boosted (T : Trial) (inside : Prop) (u : ℝ) : ℝ :=
  binMean T.t u (fun c => if inside ∧ 3 ≤ c ∧ T.v + bonus c ≤ (c : ℝ)*T.a+T.b
    then (c : ℝ)*T.a+T.b else if 3 ≤ c then T.v + bonus c else if 2 ≤ c then T.v else 0)

theorem boosted_eq {J : Type} (T : Trial) (P : Finset J) (j : J) (u : ℝ) :
    boosted T (j ∈ P) u = binMean T.t u (roundedScore T.a T.b T.v P j) := by
  unfold boosted
  congr 1
  funext c
  unfold roundedScore useStar
  split_ifs <;> rfl

section
structure Mixture where
  count : ℕ
  trial : Fin count → Trial
  w : Fin count → ℝ
  D : ℝ
  H : ℝ
  B : ℝ
  lo : ℝ
  hi : ℝ

def Mixture.Valid (M : Mixture) (n q d m N : ℕ) (ε : ℝ) : Prop :=
  (∀ i, (M.trial i).Valid N ∧ 16 ≤ (M.trial i).z ∧ 3/2*Real.log 2 ≤ (M.trial i).K) ∧ (∀ i, 0 ≤ M.w i) ∧ 0 < ∑ i, M.w i ∧
  M.H ≤ 0 ∧ 0 ≤ M.B ∧
  (∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ inside : Prop,
    (inside → M.lo ≤ u) → (¬inside → u ≤ M.hi) →
    u ≤ M.D + M.H * (if inside then u else 0) + M.B*u^2 +
      ∑ i, M.w i * boosted (M.trial i) inside u) ∧
  n*M.D + M.H*((d+1 : Nat) : ℝ) + M.B*(d + ((m:ℝ)-d)/N) +
    ∑ i, M.w i * ((M.trial i).cost n q d m N ε + Real.log ((2:ℝ)^262)) ≤ m

variable {F I J : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {d m N : Nat} {ε : ℝ}

theorem mixture_bound (embed : I ↪ F) (bad : Finset (J → I)) (ne : bad.Nonempty)
    (P : (J → I) → Finset J) (p : (J → I) → J → ℝ)
    (wit : ∀ u ∈ bad, Witness embed u (P u) (p u) d m N ε)
    (M : Mixture) (ok : M.Valid (Fintype.card J) (Fintype.card I) d m N ε)
    (band : ∀ u ∈ bad, ∀ j, (j ∈ P u → M.lo ≤ p u j) ∧ (j ∉ P u → p u j ≤ M.hi)) :
    Real.log ((2:ℝ)^262) ≤ Real.log ((Fintype.card (J → I) : ℝ) / bad.card) := by
  obtain ⟨trials,weights,pos,hH,hB,point,budget⟩ := ok
  refine conditional_dual bad ne p (fun u => prefixFreq (P u) (p u))
    (fun i u j => boosted (M.trial i) (j ∈ P u) (p u j)) M.w
    (fun i => (M.trial i).cost (Fintype.card J) (Fintype.card I) d m N ε)
    m (↑(d+1 : Nat)) (d + ((m:ℝ)-d)/N) M.D M.H M.B _ _
    (fun u hu => (wit u hu).2.1) (fun u hu => (wit u hu).2.2.1)
    (fun u hu => (wit u hu).2.2.2.1) weights pos hH hB ?_ ?_ budget
  · intro u hu j
    obtain ⟨lo,hi⟩ := (wit u hu).2.2.2.2.1 j
    have h := point (p u j) lo hi (j ∈ P u) (band u hu j).1 (band u hu j).2
    unfold prefixFreq
    by_cases hj : j ∈ P u
    · simp only [ite_eq_left hj] at h ⊢
      exact h
    · simp only [ite_eq_right hj] at h ⊢
      exact h
  · intro i
    obtain ⟨⟨ht,cap,hg,hr,hx,le,hz,ha,hb,hv,hK,hp,h0,hs⟩,hz1,hk2⟩ := trials i
    let : NeZero (M.trial i).t := ⟨ht.ne'⟩
    simp_rw [boosted_eq]
    exact iid_conditional (t := (M.trial i).t) (d := d) (m := m) (N := N) (ε := ε) embed hg hr hx le hz ha hb hv hz1 hK hp h0 hs hk2 cap P p bad ne
      (fun u hu => (wit u hu).1 _)
end
/-- Clipping allowance in millionths so the upward rounding is less than one mark. -/
def fineLoss (L : Layer) : ℝ := ((L.e : ℝ)/1000000) * (L.d+1 : Nat)

def fineFee (R : RawTrial) (L : Layer) (fee : ℤ) : Bool :=
  decide (R.K * (↑(R.t*L.e*(L.d+1)*L.N + L.m*(R.t*(R.t-1)/2)*1000000 : Nat) : ℤ) ≤
    fee * (1000000*L.N))
theorem fineFee_le (R : RawTrial) (L : Layer) (fee : ℤ)
    (pos : 0 < L.N) (ok : fineFee R L fee = true) :
    (R.K : ℝ) * (R.t*(fineLoss L) + (L.m : ℝ)*R.t.choose 2/L.N) ≤ fee := by
  have pn : (0 : ℝ) < L.N := by exact_mod_cast pos
  simp only [fineFee,← Nat.choose_two_right] at ok
  have h := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true ok)
  push_cast at h
  unfold fineLoss
  push_cast
  field_simp
  linarith only [h]

theorem fineCost_le (R : RawTrial) (L : Layer) (fee : ℤ)
    (pos : 0 < L.N) (ok : R.good L.N = true) (check : R.checkMass L.d = true)
    (feeOk : fineFee R L fee = true) :
    R.trial.cost L.n (2^64) L.d L.m L.N (fineLoss L) ≤ (R.price L fee : ℝ)*unitLog := by
  obtain ⟨_,_,_,_,hx,hy⟩ := R.valid _ ok
  have hu := R.mass_bound _ hy check
  have a := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg L.n)
  have b := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg ((R.t-1)*(L.d+1)))
  have c := mul_le_mul_of_nonneg_right (fineFee_le R L fee pos feeOk) unitLog_pos.le
  simp only [Trial.cost,RawTrial.trial,bandCost,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,RawTrial.price,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
  unfold RawTrial.mass at a
  linarith only [a,b,c]

structure Entry where
  raw : RawTrial
  fee : ℤ
  t : Nat
  w : ℤ
  A : ℤ
  b : ℤ
  V : ℤ
  cost : ℤ
  starStart : Nat

def Entry.check (E : Entry) (L : Layer) : Bool :=
  E.raw.good L.N && E.raw.checkMass L.d && fineFee E.raw L E.fee &&
    decide (0 < E.w) && decide (E.t = E.raw.t) && decide (E.A = E.raw.A) &&
    decide (E.b = E.raw.B) && decide (E.V = E.raw.V) &&
    decide (E.cost = E.raw.price L E.fee) &&
    decide (16 * E.raw.z.den ≤ E.raw.z.num) && decide (3 * 2^47 ≤ E.raw.K) && decide (3 ≤ E.raw.t)

def Entry.weight (E : Entry) : ℝ := (E.w : ℝ)/((scale : ℝ)^2*unitLog)
def Entry.charge (E : Entry) : ℤ := E.w*(E.cost+262*scale)
def Entry.value (E : Entry) (pre : Bool) (l : Nat) : ℤ :=
  if pre ∧ E.starStart ≤ l then gridWeighted grid precision l E.t E.A E.b E.V E.w pre
  else gridWeighted grid precision l E.t 0 (E.V + 5*2^47) E.V E.w true - penalty l E.t E.w

-- The grid chooses which of the two lower bounds to check at each point.
-- Either choice is sound, even when the suggested crossover is suboptimal.
theorem Entry.value_le (E : Entry) (pre : Bool) (l : Nat) :
    E.value pre l ≤ max (gridWeighted grid precision l E.t E.A E.b E.V E.w pre)
      (gridWeighted grid precision l E.t 0 (E.V + 5*2^47) E.V E.w true - penalty l E.t E.w) := by
  unfold value
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

structure RawBand where
  D : ℤ
  H : ℤ
  B : ℤ
  lo : Nat
  hi : Nat
  tests : List Entry
  front : List Nat
  rest : List Nat

def RawBand.mix (M : RawBand) : Mixture :=
  ⟨M.tests.length,fun i => (M.tests.get i).raw.trial,fun i => (M.tests.get i).weight,
    (M.D:ℝ)/(scale:ℝ)^2,(M.H:ℝ)/scale,(M.B:ℝ)/scale,(M.lo:ℝ)/grid,(M.hi:ℝ)/grid⟩

def RawBand.cell (M : RawBand) (pre : Bool) (l h : Nat) : Bool :=
  cellCheck scale grid M.D M.H M.B ((M.tests.map fun E => E.value pre l).sum) pre l h

def RawBand.budget (M : RawBand) (L : Layer) : Bool :=
  decide (((L.n:ℤ)*M.D + M.H*(L.d+1)*scale + (M.tests.map Entry.charge).sum)*L.N +
    M.B*scale*((L.d:ℤ)*L.N + L.m - L.d) ≤ (L.m:ℤ)*scale^2*L.N)

def RawBand.check (M : RawBand) (L : Layer) : Bool :=
  decide (0 < L.N) && decide (0 < M.tests.length) && decide (M.H ≤ 0) &&
  decide (0 ≤ M.B) && M.tests.all (fun E => E.check L) && M.budget L &&
  checkBandGrid grid M.lo M.hi M.cell M.front M.rest

theorem entry_sum (tests : List Entry) (f : Entry → ℤ) :
    ((tests.map f).sum : ℝ) = ∑ i : Fin tests.length, (f (tests.get i) : ℝ) := by
  have eq : (tests.map f).sum = ∑ i : Fin tests.length, f (tests.get i) := by
    rw [← Fin.sum_ofFn]
    apply congrArg List.sum
    apply List.ext_getElem
    · simp
    intro i hi _
    simp
  rw [eq,Int.cast_sum]

variable {E : Entry} {L : Layer}

theorem Entry.sound (ok : E.check L = true) (pos : 0 < L.N) :
    (E.raw.trial.Valid L.N ∧ 16 ≤ E.raw.trial.z ∧ 3/2*Real.log 2 ≤ E.raw.trial.K) ∧ 0 < E.weight ∧
    E.weight * (E.raw.trial.cost L.n (2^64) L.d L.m L.N (fineLoss L) + Real.log ((2:ℝ)^262)) ≤
      (E.charge : ℝ)/(scale:ℝ)^2 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨good,mass,fee,w,_,_,_,_,cost,zz,kk,_⟩ := ok
  have sp := scale_pos
  have wp : (0 : ℝ) < E.w := by exact_mod_cast w
  have up := unitLog_pos
  have pw : 0 < E.weight := by unfold weight; positivity
  refine ⟨⟨(E.raw.valid _ good).1,?_,?_⟩,pw,?_⟩
  · change 16 ≤ (E.raw.z.num:ℝ) / E.raw.z.den
    apply (le_div_iff₀ (by unfold Ratio.den; positivity)).mpr
    exact_mod_cast zz
  · change _ ≤ (E.raw.K:ℝ) * unitLog
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr kk) up.le)
    unfold unitLog
    push_cast
    exact le_of_eq (by ring)
  have eq : Real.log ((2:ℝ)^262) = 262 * (scale : ℝ) * unitLog := by
    rw [Real.log_pow]
    unfold scale unitLog
    push_cast
    ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (add_le_add (fineCost_le E.raw L E.fee pos good mass fee) le_rfl) pw.le).trans_eq ?_
  unfold charge weight
  rw [cost]
  push_cast
  field_simp

theorem Entry.score (ok : E.check L = true) {l : Nat} {u : ℝ}
    (hl : l ≤ grid) (low : (l:ℝ)/grid ≤ u) (high : u ≤ 1) (pre : Bool) :
    (E.value pre l : ℝ)/(scale:ℝ)^2 ≤ E.weight * boosted E.raw.trial (pre = true) u := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨good,_,_,w,t,a,b,v,_,_,_,ht3⟩ := ok
  obtain ⟨_,ht,ha,hv,_⟩ := E.raw.valid _ good
  have sp := scale_pos
  have up := unitLog_pos
  have h := gridWeighted_le (P := precision) (by decide : 0 < grid) (by decide)
    (by decide) hl ht low high up.le E.raw.A E.raw.B E.raw.V E.w ha hv w.le pre
  have h2 := pair_grid hl low high ht3 E.raw.V E.w hv w.le
  have hu : 0 ≤ u := le_trans (by positivity) low
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hb (i : ℕ) : 0 ≤ bonus i := by unfold bonus; split <;> positivity
  have hmax : ((max (gridWeighted grid precision l E.raw.t E.raw.A E.raw.B E.raw.V E.w pre)
        (gridWeighted grid precision l E.raw.t 0 (E.raw.V + 5*2^47) E.raw.V E.w true - penalty l E.raw.t E.w) : ℤ) : ℝ) *
        unitLog ≤ (E.w:ℝ) * boosted E.raw.trial (pre = true) u := by
    rw [Int.cast_max,max_mul_of_nonneg _ _ up.le]
    apply max_le
    · refine h.trans (mul_le_mul_of_nonneg_left (binMean_mono_score _ hu high ?_) (by exact_mod_cast w.le))
      intro i
      simp only [numericScore,RawTrial.trial]
      by_cases hi : 3 ≤ i
      · have h2i : 2 ≤ i := by omega
        by_cases hp : pre = true
        · simp only [hp,hi,h2i,true_and,ite_true]
          split <;> split <;> linarith [hb i]
        · simp only [hp,Bool.false_eq_true,hi,h2i,false_and,ite_false,ite_true]
          linarith [hb i]
      · simp only [hi,and_false,false_and,ite_false,le_refl]
    · refine h2.trans (mul_le_mul_of_nonneg_left (binMean_mono_score _ hu high ?_) (by exact_mod_cast w.le))
      intro i
      simp only [pairs,RawTrial.trial]
      split_ifs <;> first | omega | linarith
  refine le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (E.value_le pre l)) (sq_nonneg _)) ?_
  unfold weight
  rw [t,a,b,v,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm (_^2) unitLog,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hmax (sq_nonneg _)


theorem RawBand.budget_le (M : RawBand) (L : Layer) (pos : 0 < L.N)
    (ok : M.budget L = true) :
    (L.n:ℝ)*M.mix.D + M.mix.H * ((L.d+1:Nat):ℝ) +
    M.mix.B*(L.d + ((L.m:ℝ)-L.d)/L.N) +
    ((M.tests.map Entry.charge).sum : ℝ)/(scale:ℝ)^2 ≤ L.m := by
  have sp := scale_pos
  have pn : (0 : ℝ) < L.N := by exact_mod_cast pos
  unfold budget at ok
  have h := (of_decide_eq_true ok)
  have cast {x y : ℤ} (le : x ≤ y) : (x:ℝ) ≤ y := by exact_mod_cast le
  have b := cast h
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_one] at b
  simp only [mix,Nat.cast_succ]
  field_simp
  linarith only [b]

theorem RawBand.valid (M : RawBand) (L : Layer) (ok : M.check L = true) :
    M.mix.Valid L.n (2^64) L.d L.m L.N (fineLoss L) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc,List.all_eq_true] at ok
  obtain ⟨pn,count,hH,hB,tests,budget,cells⟩ := ok
  have checked (i : Fin M.tests.length) := tests _ (List.get_mem M.tests i)
  have sound (i : Fin M.tests.length) := Entry.sound (checked i) pn
  have sp := scale_pos
  let : Nonempty (Fin M.tests.length) := ⟨⟨0,count⟩⟩
  refine ⟨fun i => (sound i).1,fun i => (sound i).2.1.le,?_,?_,?_,?_,?_⟩
  · exact sum_pos (fun i _ => (sound i).2.1) (univ_nonempty : (univ : Finset (Fin M.tests.length)).Nonempty)
  · exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hH : (M.H:ℝ) ≤ 0) sp.le
  · exact div_nonneg (by exact_mod_cast hB : (0:ℝ) ≤ M.B) sp.le
  · intro u h0 h1 inside low high
    obtain ⟨pre,l,h,e,lh,hg,a,b,c⟩ := band_grid_cover (by decide : 0 < grid)
      cells h0 h1 inside low high
    rw [← propext e]
    unfold cell at c
    have sc : (((M.tests.map fun E => E.value pre l).sum : ℤ) : ℝ)/(scale:ℝ)^2 ≤
        ∑ i : Fin M.tests.length, (M.tests.get i).weight *
          boosted (M.tests.get i).raw.trial (pre = true) u := by
      rw [entry_sum,sum_div]
      exact sum_le_sum fun i _ => Entry.score (checked i) (lh.trans hg) a h1 pre
    have cmp := cellCheck_sound (by decide : 0 < scale) (by decide : 0 < grid)
      (by decide) hH hB a b c sc
    cases pre <;> simp only [Bool.false_eq_true,ite_true,ite_false,mix] at cmp ⊢ <;> exact cmp
  · refine le_trans (add_le_add le_rfl ?_) (M.budget_le L pn budget)
    rw [entry_sum,sum_div]
    exact sum_le_sum fun i _ => (sound i).2.2

theorem band_union {Ω T : Type*} [Fintype Ω] (bad : Finset Ω)
    (bands : Finset T) (small : bands.card ≤ 64) (event : T → Finset Ω)
    (cover : ∀ o ∈ bad, ∃ t ∈ bands, o ∈ event t)
    (bound : ∀ t ∈ bands, (event t).Nonempty →
      Real.log ((2 : ℝ)^262) ≤ Real.log ((Fintype.card Ω : ℝ) / (event t).card)) :
    bad.card * 2^256 ≤ Fintype.card Ω := by
  have count (t) (ht : t ∈ bands) : (event t).card * 2^262 ≤ Fintype.card Ω := by
    rcases (event t).eq_empty_or_nonempty with h|h
    · simp [h]
    have hb : (0 : ℝ) < (event t).card := by exact_mod_cast card_pos.mpr h
    have hn := hb.trans_le (Nat.cast_le.mpr (card_le_univ (event t)))
    have p := (Real.log_le_log_iff (by positivity) (div_pos hn hb)).mp (bound t ht h)
    rw [le_div_iff₀ hb,mul_comm] at p
    exact_mod_cast p
  have incl : bad ⊆ bands.biUnion event := fun o ho => mem_biUnion.mpr (cover o ho)
  have size := (card_le_card incl).trans card_biUnion_le
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 64)
  rw [Nat.mul_assoc,show 2^256 * 64 = (2:Nat)^262 by decide]
  refine (Nat.mul_le_mul_right _ size).trans ?_
  rw [sum_mul]
  refine (sum_le_sum count).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ small
/-- Different bands may use different trials. The cover is checked on a
single scalar, the smallest selected frequency, or one for an empty prefix. -/
structure Cover (n q d m N : Nat) (ε : ℝ) where
  count : Nat
  small : count ≤ 64
  mix : Fin count → Mixture
  valid : ∀ i, (mix i).Valid n q d m N ε
  covers : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ∃ i, (mix i).lo ≤ y ∧ y ≤ (mix i).hi
variable {F I J : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {d m N : Nat} {ε : ℝ}

omit [Fintype J] in
theorem cutoff (P : Finset J) (p : J → ℝ)
    (rangeP : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (sorted : ∀ i ∈ P, ∀ j ∉ P, p j ≤ p i) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ ∀ j, (j ∈ P → y ≤ p j) ∧ (j ∉ P → p j ≤ y) := by
  rcases P.eq_empty_or_nonempty with h|h
  · subst P
    exact ⟨1,zero_le_one,le_rfl,fun j => ⟨(fun hj => by simp at hj),fun _ => (rangeP j).2⟩⟩
  obtain ⟨i,hi,least⟩ := P.exists_min_image p h
  exact ⟨p i,(rangeP i).1,(rangeP i).2,fun j => ⟨least j,sorted i hi j⟩⟩

theorem count_witnesses [instJ : DecidableEq J] (v : I ↪ F)
    (C : Cover (Fintype.card J) (Fintype.card I) d m N ε)
    (bad : Finset (J → I))
    (wit : ∀ x ∈ bad, ∃ P p, Witness v x P p d m N ε) :
    bad.card * 2^256 ≤ Fintype.card (J → I) := by
  have he : instJ = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst instJ
  choose! P p good using wit
  let event := fun i => bad.filter fun x => ∀ j,
    (j ∈ P x → (C.mix i).lo ≤ p x j) ∧ (j ∉ P x → p x j ≤ (C.mix i).hi)
  refine band_union bad univ (by rw [card_univ,Fintype.card_fin]; exact C.small) event ?_ ?_
  · intro x hx
    obtain ⟨y,lo,hi,split⟩ := cutoff (P x) (p x) (good x hx).2.2.2.2.1 (good x hx).2.2.2.2.2
    obtain ⟨i,left,right⟩ := C.covers y lo hi
    refine ⟨i,mem_univ _,mem_filter.mpr ⟨hx,fun j => ?_⟩⟩
    exact ⟨fun h => left.trans ((split j).1 h),fun h => ((split j).2 h).trans right⟩
  · intro i _ ne
    exact mixture_bound v _ ne P p (fun x hx => good x (mem_filter.mp hx).1)
      (C.mix i) (C.valid i) (fun _ hx => (mem_filter.mp hx).2)
/-- Overlap is permitted. Every new band must start no later than the
previous upper endpoint, and the final one must reach the full grid. -/
def bandsChain (prev : Nat) : List RawBand → Bool
  | [] => false
  | m :: rest => decide (m.lo ≤ prev) &&
      (if rest.isEmpty then decide (grid ≤ m.hi) else bandsChain m.hi rest)

def bandsOK (bands : List RawBand) : Bool :=
  decide (bands.length ≤ 64) && bandsChain 0 bands

theorem bandsChain_covers {prev : Nat} {bands : List RawBand} {y : ℝ}
    (chain : bandsChain prev bands = true) (low : (prev:ℝ)/grid ≤ y) (high : y ≤ 1) :
    ∃ b ∈ bands, b.mix.lo ≤ y ∧ y ≤ b.mix.hi := by
  have pos : (0:ℝ) < grid := by exact_mod_cast (show 0 < grid by decide)
  induction bands generalizing prev with
  | nil => simp [bandsChain] at chain
  | cons m rest ih =>
    rw [bandsChain,Bool.and_eq_true,decide_eq_true_eq] at chain
    have left : m.mix.lo ≤ y := le_trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr chain.1) pos.le) low
    by_cases right : y ≤ m.mix.hi
    · exact ⟨m,List.mem_cons_self,left,right⟩
    have h := chain.2
    split at h
    · have cover : grid ≤ m.hi := of_decide_eq_true h
      have reach : 1 ≤ (m.hi:ℝ)/grid := (one_le_div pos).mpr (Nat.cast_le.mpr cover)
      exact (right (high.trans reach)).elim
    · obtain ⟨b,hb,hit⟩ := ih h (le_of_not_ge right)
      exact ⟨b,List.mem_cons_of_mem _ hb,hit⟩

/-- Supply the small adjacency proof separately from the independently
checked band certificates. No arithmetic check is repeated in this step. -/
def layerCover (L : Layer) (bands : List RawBand) (adj : bandsOK bands = true)
    (checks : bands.all (fun b => b.check L) = true) : Cover L.n (2^64) L.d L.m L.N (fineLoss L) := by
  rw [bandsOK,Bool.and_eq_true,decide_eq_true_eq] at adj
  rw [List.all_eq_true] at checks
  refine ⟨bands.length,adj.1,fun i => (bands.get i).mix,?_,?_⟩
  · intro i
    exact RawBand.valid (bands.get i) L (checks _ (List.get_mem bands i))
  · intro y low high
    obtain ⟨b,mem,hit⟩ := bandsChain_covers adj.2 (by simpa using low) high
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
    exact ⟨i,by rw [hi]; exact hit⟩

end
end Lvm6.Balanced.Adaptive.DensePrefix.Guess

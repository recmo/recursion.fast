import PackedBEEPTriples

-- Adapted from the #901 BEEP proofs (3d5149f), using the packed verifier sample.
namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)
open scoped NNReal

/-- A bad prefix consumes this mass before any retry or grinding charge. -/
def seedRate (d m k L t : Nat) : ℝ≥0 :=
  ((tripleCount (Fintype.card E2) * L^3 * (d+1+m)^k : Nat) : ℝ≥0) /
    ((tripleFloor t * Fintype.card E2 ^ k : Nat) : ℝ≥0)

variable (Q : Wd E2 n (m+1)) (A d : Nat)

theorem risky_rate (t k L : Nat) (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (pos : 2 * Fintype.card E2 < t)
    (cap : ∀ a, (foldList dom Q A d a).card ≤ L) :
    density (riskySeeds dom Q A d t k) ≤ seedRate d m k L t := by
  have qpos : 0 < Fintype.card E2 := Fintype.card_pos
  have tp : 0 < tripleFloor t := by
    unfold tripleFloor
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  rw [density,seedRate,div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity)]
  have h := Nat.mul_le_mul_right (Fintype.card E2 ^ k) (risky_count dom Q A d t k L big size cap)
  have he : tripleCount (Fintype.card E2) * (L^3 * ((d+1+m) * Fintype.card E2 ^ m)^k) *
        Fintype.card E2 ^ k =
      tripleCount (Fintype.card E2) * L^3 * (d+1+m)^k * Fintype.card (ProbeVector m k) := by
    rw [Fintype.card_fun,Fintype.card_fin,probe_card,pow_succ (Fintype.card E2) m,mul_pow,mul_pow]
    ring
  rw [he,mul_assoc _ (tripleFloor t)] at h
  exact_mod_cast h

theorem safe_loss {W : Tup E2 (m+1) →ₗ[E2] E2} {σ : E2} {B : Tup E2 (m+1) → Prop}
    {r : RoundData} {k t : Nat} {z : ProbeVector m k}
    (safe : z ∉ riskySeeds dom Q A d t k) (reads : ∀ i, readAt r (z i)) :
    (roundLoss dom Q W σ A d B r).card < t := by
  by_contra! h
  exact safe (mem_filter.mpr ⟨mem_univ _,W,σ,B,r,reads,h⟩)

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

variable {m k j : Nat}

/-- After a fold each retained probe has lost its leading axis.
The fresh probes occupy the final slots of the new vector. -/
def probeShift (z : ProbeVector (m+1) k) (w : ProbeVector m j) : ProbeVector m (k+j) :=
  Fin.append (fun i => strip (z i)) w

/-- Keeping the discarded axes gives a bijection even when no probes arrive. -/
def probeShiftEquiv (m k j : Nat) :
    (ProbeVector (m+1) k × ProbeVector m j) ≃ (ProbeVector m (k+j) × (Fin k → E2)) where
  toFun p := (probeShift p.1 p.2,fun i => (p.1 i).2 0)
  invFun p := (fun i => ((p.1 (Fin.castAdd j i)).1,
      Fin.cons (p.2 i) (p.1 (Fin.castAdd j i)).2),
    fun i => p.1 (Fin.natAdd k i))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      simp only [probeShift,Fin.append_left,strip,Fin.cons_self_tail,Prod.mk.eta]
    · funext i
      simp only [probeShift,Fin.append_right]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp only [probeShift,strip,Fin.tail_cons,Prod.mk.eta,Fin.append_castAdd_natAdd]
    · funext i
      simp only [Fin.cons_zero]

def shiftPreimage (m k j : Nat) (S : Finset (ProbeVector m (k+j))) :
    Finset (ProbeVector (m+1) k × ProbeVector m j) :=
  univ.filter fun p => probeShift p.1 p.2 ∈ S

theorem shift_preimage_card (m k j : Nat) (S : Finset (ProbeVector m (k+j))) :
    (shiftPreimage m k j S).card = S.card * Fintype.card E2 ^ k := by
  calc
    _ = (S ×ˢ (univ : Finset (Fin k → E2))).card := by
      apply Finset.card_equiv (probeShiftEquiv m k j)
      intro p
      simp only [shiftPreimage,mem_filter,mem_product,mem_univ,true_and,and_true,
        probeShiftEquiv,Equiv.coe_fn_mk]
    _ = _ := by rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin]

theorem shift_uniform (m k j : Nat) (S : Finset (ProbeVector m (k+j))) :
    (shiftPreimage m k j S).card * Fintype.card (ProbeVector m (k+j)) =
      S.card * Fintype.card (ProbeVector (m+1) k × ProbeVector m j) := by
  have extra : Fintype.card (Fin k → E2) = Fintype.card E2 ^ k := by
    rw [Fintype.card_fun,Fintype.card_fin]
  rw [shift_preimage_card,Fintype.card_congr (probeShiftEquiv m k j),Fintype.card_prod,extra]
  ring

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

variable {m k j : Nat}

/-- Membership depends only on the probe coordinates in a check. -/
def readIn (cs : List Check) (z : Probe m) : Prop :=
  ∃ c ∈ cs, z = (c.z.toE2,axes m c.weights.tail)

theorem readAt_iff (r : RoundData) (z : Probe m) :
    readAt r z ↔ readIn r.cs z := by
  have eq : r.cs.zipIdx.map Prod.fst = r.cs := by simp
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i.val.1,?_,hi⟩
    simpa only [eq] using List.mem_map_of_mem (f := Prod.fst) i.property
  · rintro ⟨c,hc,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc : c ∈ r.cs.zipIdx.map Prod.fst)
    exact ⟨⟨i,hi⟩,h⟩

theorem readIn_append (cs ds : List Check) (z : Probe m) :
    readIn (cs ++ ds) z ↔ readIn cs z ∨ readIn ds z := by
  simp only [readIn,List.mem_append,or_and_right,exists_or]

/-- Passing to the next folded word consumes only the first remaining
lane coordinate of a live probe, regardless of the fold and advice. -/
theorem readAt_strip {r : RoundData} {z : Probe (m+1)} (a b : FE2)
    (h : readAt r z) : readIn (advance r.cs a b r.advice) (strip z) := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨updateOne a b (r.advice i.val.2) i.val.1,?_,?_⟩
  · exact List.mem_map_of_mem (f := fun ci : Check × Nat =>
      updateOne a b (r.advice ci.2) ci.1) i.property
  · simp only [strip,axes,Fin.tail_cons,updateOne]

theorem readAt_next {r r' : RoundData} {a b : FE2} {fresh : List Check}
    {z : ProbeVector (m+1) k} {w : ProbeVector m j}
    (step : r'.cs = advance r.cs a b r.advice ++ fresh)
    (old : ∀ i, readAt r (z i)) (new : ∀ i, readIn fresh (w i)) :
    ∀ i, readAt r' (Fin.append (fun t => strip (z t)) w i) := by
  intro i
  rw [readAt_iff,step,readIn_append]
  refine Fin.addCases (fun l => ?_) (fun u => ?_) i
  · rw [Fin.append_left]
    exact Or.inl (readAt_strip a b (old l))
  · rw [Fin.append_right]
    exact Or.inr (new u)
end
end Lvm6.Balanced.Adaptive
namespace Lvm6.Balanced.Adaptive
open Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Joint draw of a fold challenge and the fresh sample coordinates. -/
def progressFiber (shift : α → γ → δ) (badNext : β → Finset δ) (a : α) : Finset (β × γ) :=
  univ.filter fun x => shift a x.2 ∈ badNext x.1

def progressHeavy (shift : α → γ → δ) (badNext : β → Finset δ) (p : ℝ≥0) : Finset α :=
  univ.filter fun a => p < density (progressFiber shift badNext a)

omit [Fintype δ] in
/-- Count each bad successor with its full multiplicity in the previous
sample coordinates and fresh coordinates, before conditioning on a fold. -/
theorem progress_count (shift : α → γ → δ) (badNext : β → Finset δ) (C : Nat)
    (uniform : ∀ S : Finset δ, (univ.filter fun x : α × γ => shift x.1 x.2 ∈ S).card =
      S.card * C) :
    (∑ a, (progressFiber shift badNext a).card) = ∑ b, (badNext b).card * C := by
  calc
    _ = ∑ b, (univ.filter fun x : α × γ => shift x.1 x.2 ∈ badNext b).card := by
      simp only [progressFiber,card_filter,Fintype.sum_prod_type]
      rw [sum_comm]
    _ = _ := sum_congr rfl fun b _ => uniform (badNext b)

variable [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]

/-- Markov bound on previous sample states with excessive conditional
transition probability. Each challenge may have its own successor set. -/
theorem progress_mass (shift : α → γ → δ) (badNext : β → Finset δ) (C : Nat)
    (r p : ℝ≥0)
    (uniform : ∀ S : Finset δ, (univ.filter fun x : α × γ => shift x.1 x.2 ∈ S).card =
      S.card * C)
    (size : Fintype.card α * Fintype.card γ = Fintype.card δ * C)
    (bound : ∀ b, density (badNext b) ≤ r) (pos : 0 < p) :
    density (progressHeavy shift badNext p) ≤ r / p := by
  have posBC : (0 : ℝ≥0) < Fintype.card (β × γ) := by exact_mod_cast Fintype.card_pos
  have posD : (0 : ℝ≥0) < Fintype.card δ := by exact_mod_cast Fintype.card_pos
  have posA : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have high : (∑ a, density (progressFiber shift badNext a)) ≤ (Fintype.card α : ℝ≥0) * r := by
    unfold density
    rw [← sum_div,← Nat.cast_sum,progress_count shift badNext C uniform]
    apply (div_le_iff₀ posBC).mpr
    have per (b : β) : ((badNext b).card : ℝ≥0) * C ≤ r * Fintype.card δ * C :=
      mul_le_mul_of_nonneg_right
        ((div_le_iff₀ posD).mp (bound b)) bot_le
    simp only [Nat.cast_sum,Nat.cast_mul]
    refine (sum_le_sum (fun b _ => per b)).trans_eq ?_
    have scale : (Fintype.card α : ℝ≥0) * Fintype.card γ = (Fintype.card δ : ℝ≥0) * C := by
      exact_mod_cast size
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,
      mul_assoc r (Fintype.card δ : ℝ≥0) (C : ℝ≥0),← scale]
    ring
  have low : ((progressHeavy shift badNext p).card : ℝ≥0) * p ≤
      ∑ a, density (progressFiber shift badNext a) := by
    calc
      _ = ∑ _a ∈ progressHeavy shift badNext p, p := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ a ∈ progressHeavy shift badNext p, density (progressFiber shift badNext a) :=
        sum_le_sum fun a ha => (mem_filter.mp ha).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => bot_le)
  apply (le_div_iff₀ pos).mpr
  rw [density,div_mul_eq_mul_div]
  exact (div_le_iff₀ posA).mpr
    ((low.trans high).trans_eq (mul_comm _ _))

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
open scoped NNReal
variable {k j : Nat}

theorem union_density {α : Type} [Fintype α] [DecidableEq α] (S T : Finset α) :
    density (S ∪ T) ≤ density S + density T := by
  unfold density
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le S T)) bot_le

theorem pair_product {α : Type} [Fintype α] [Nonempty α] (S : Finset ChallengePair) :
    density (S ×ˢ (univ : Finset α)) = (S.card : ℝ≥0) / 2^256 := by
  unfold density
  rw [card_product,card_univ,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero)]
  rw [Fintype.card_prod,card_E2,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← pow_add]

variable (Q : Wd E2 n (m+2)) (A d : Nat) (t : Nat)
    (next : ChallengePair → Finset (ProbeVector m (k+j))) (p : ℝ≥0)

def riskyStep : Finset (ProbeVector (m+1) k) :=
  riskySeeds dom Q A d t k ∪ progressHeavy (probeShift (j := j)) next p

theorem step_rate (L : Nat) (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (pos : 2 * Fintype.card E2 < t)
    (cap : ∀ a, (foldList dom Q A d a).card ≤ L)
    (r : ℝ≥0) (bound : ∀ b, density (next b) ≤ r) (pp : 0 < p) :
    density (riskyStep dom Q A d t next p) ≤ seedRate d (m+1) k L t + r / p := by
  refine (union_density _ _).trans (add_le_add (risky_rate dom Q A d t k L big size pos cap) ?_)
  refine progress_mass _ next (Fintype.card E2 ^ k) r p ?_ ?_ bound pp
  · intro S
    rw [← shift_preimage_card m k j S]
    congr 1
    ext x
    simp only [shiftPreimage,mem_filter]
  have eq := Fintype.card_congr (probeShiftEquiv m k j)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun (α := Fin k) (β := E2),
    Fintype.card_fin] at eq
  exact eq

def transitionLoss (immediate : Finset ChallengePair) (z : ProbeVector (m+1) k) :
    Finset (ChallengePair × ProbeVector m j) :=
  (immediate ×ˢ univ) ∪ progressFiber probeShift next z

theorem transition_rate (W : Tup E2 (m+2) →ₗ[E2] E2) (σ : E2)
    (B : Tup E2 (m+2) → Prop) (r : RoundData) {z : ProbeVector (m+1) k}
    (safe : z ∉ riskyStep dom Q A d t next p) (reads : ∀ i, readAt r (z i)) :
    density (transitionLoss next (roundLoss dom Q W σ A d B r) z) ≤
      (t : ℝ≥0) / 2^256 + p := by
  rw [riskyStep,mem_union,not_or] at safe
  refine (union_density _ _).trans (add_le_add ?_ ?_)
  · rw [pair_product]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (safe_loss dom Q A d safe.1 reads).le) bot_le
  · exact le_of_not_gt (fun h => safe.2 (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem transition_clear (immediate : Finset ChallengePair) (z : ProbeVector (m+1) k)
    (a : ChallengePair) (w : ProbeVector m j)
    (clear : (a,w) ∉ transitionLoss next immediate z) :
    a ∉ immediate ∧ probeShift z w ∉ next a := by
  simpa only [transitionLoss,progressFiber,mem_union,mem_product,mem_univ,and_true,
    mem_filter,true_and,not_or] using clear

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
open scoped NNReal

/-- m lane variables remain after this fold, with k live probes.
A block ends before the next independent seed or at the terminal fold. -/
inductive ProbePath : Nat → Nat → Type where
  | last {m k : Nat} (c : Nat) : ProbePath m k
  | step {m k : Nat} (j c g : Nat) (tail : ProbePath m (k+j)) : ProbePath (m+1) k

namespace ProbePath

def cutoff (c : Nat) := (c+2) * Fintype.card E2
def reserve (g : Nat) : ℝ≥0 := g / (Fintype.card E2 : ℝ≥0)

def mass (d L : Nat) : {m k : Nat} → ProbePath m k → ℝ≥0
  | m,k,.last c => seedRate d m k L (cutoff c)
  | m+1,k,.step _ c g tail => seedRate d (m+1) k L (cutoff c) + mass d L tail / reserve g

def valid : {m k : Nat} → ProbePath m k → Prop
  | _,_,.last c => 0 < c
  | _,_,.step _ c g tail => 0 < c ∧ 0 < g ∧ valid tail

def lists (d L : Nat) : {m k : Nat} → ProbePath m k → Wd E2 n (m+1) → Nat → Prop
  | _,_,.last _,Q,A => ∀ a, (foldList dom Q A d a).card ≤ L
  | _,_,.step _ _ _ tail,Q,A => (∀ a, (foldList dom Q A d a).card ≤ L) ∧
      ∀ a : ChallengePair, lists d L tail (foldQ dom a.1 a.2 Q) (A+1)

def bad (d : Nat) : {m k : Nat} → ProbePath m k → Wd E2 n (m+1) → Nat →
    Finset (ProbeVector m k)
  | _,k,.last c,Q,A => riskySeeds dom Q A d (cutoff c) k
  | _,_,.step _ c g tail,Q,A => riskyStep dom Q A d (cutoff c)
      (fun a => bad d tail (foldQ dom a.1 a.2 Q) (A+1)) (reserve g)

theorem cutoff_pos {c : Nat} (hc : 0 < c) : 2 * Fintype.card E2 < cutoff c :=
  Nat.mul_lt_mul_of_pos_right (by omega) Fintype.card_pos

theorem path_bound {d L k : Nat} (path : ProbePath m k) (Q : Wd E2 n (m+1)) (A : Nat)
    (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2) (ok : valid path)
    (cap : lists dom d L path Q A) : density (bad dom d path Q A) ≤ mass d L path := by
  induction path generalizing A with
  | last c =>
    rw [mass,bad]
    exact risky_rate dom Q A d _ _ L big size (cutoff_pos ok) cap
  | step j c g tail ih =>
    rw [mass,bad]
    rw [valid] at ok
    rw [lists] at cap
    exact step_rate dom Q A d _ _ _ L big size (cutoff_pos ok.1) cap.1 _
      (fun a => ih _ _ ok.2.2 (cap.2 a)) (div_pos (by exact_mod_cast ok.2.1)
        (by exact_mod_cast Fintype.card_pos))

end ProbePath
end
end Lvm6.Balanced.Adaptive

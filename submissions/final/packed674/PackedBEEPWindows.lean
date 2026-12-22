import PackedBEEPPath

namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine ProbePath
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

def window {n : Nat} {α : Type} (proj : (Fin n → E2) → α) (bad : Finset α) :=
  univ.filter fun d => proj d ∈ bad

theorem window_card {n : Nat} {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (proj : (Fin n → E2) → α) (bad : Finset α)
    (pad : (Fin n → E2) → β) (inj : Function.Injective (fun x => (proj x,pad x)))
    (size : Fintype.card α * Fintype.card β = Fintype.card (Fin n → E2))
    (price : Nat) (rate : density bad ≤ ProbePath.reserve price) :
    (window proj bad).card * 2^128 ≤ price * (2^128)^n := by
  have pos : 0 < Fintype.card α := Nat.pos_of_mul_pos_right
    (by rw [size]; exact Fintype.card_pos : 0 < Fintype.card α * Fintype.card β)
  rw [density,ProbePath.reserve,card_E2,div_le_div_iff₀ (by exact_mod_cast pos) (by positivity)] at rate
  have bound : bad.card * 2^128 ≤ price * Fintype.card α := by exact_mod_cast rate
  have h : (window proj bad).card ≤ (bad ×ˢ (univ : Finset β)).card :=
    card_le_card_of_injOn _ (fun x hx => mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩) inj.injOn
  rw [card_product,card_univ] at h
  rw [Fintype.card_fun,Fintype.card_fin,card_E2] at size
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [Nat.mul_right_comm,← size,← mul_assoc]
  exact Nat.mul_le_mul_right _ bound

-- Packed field projections adapted from #901 BalancedProof4.
def combineFields {n : Nat} {α : Type} (proj : (Fin n → E2) → α)
    (x : Fin (n+2) → E2) : ChallengePair × α :=
  ((x 0,x 1),proj (Fin.tail (Fin.tail x)))

theorem pack_bound (m : Nat) {k : Nat} (i : Fin k) :
    i.val * (m+2) + (m+2) ≤ k * (m+2) := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ i.isLt

/-- Each squeeze block contains the evaluation point, one axis consumed
by this fold, then the remaining m axes. -/
def packProbes (m k : Nat) (d : Fin (k*(m+2)) → E2) : ProbeVector m k := fun i =>
  have bound := pack_bound m i
  (d ⟨i.val * (m+2),by omega⟩,fun h => d ⟨i.val * (m+2) + 2 + h.val,by omega⟩)

def packPadding (m k : Nat) (d : Fin (k*(m+2)) → E2) : Fin k → E2 := fun i =>
  d ⟨i.val * (m+2) + 1,by have := pack_bound m i; omega⟩

theorem pack_inj (m k : Nat) :
    Function.Injective (fun d => (packProbes m k d,packPadding m k d)) := by
  intro d e h
  obtain ⟨eq,pad⟩ := Prod.mk.inj h
  funext x
  let i : Fin k := ⟨x.val / (m+2),(Nat.div_lt_iff_lt_mul (by omega)).mpr x.isLt⟩
  have pos : i.val * (m+2) + x.val % (m+2) = x.val := by
    rw [Nat.add_comm,Nat.mul_comm i.val]
    exact Nat.mod_add_div _ _
  have lt := Nat.mod_lt x.val (show 0 < m+2 by omega)
  have bound := pack_bound m i
  by_cases zero : x.val % (m+2) = 0
  · have key : x = ⟨i.val * (m+2),by omega⟩ := Fin.ext (by change x.val = i.val * (m+2); omega)
    rw [key]
    exact congrArg Prod.fst (congrFun eq i)
  by_cases one : x.val % (m+2) = 1
  · have key : x = ⟨i.val * (m+2) + 1,by omega⟩ := Fin.ext (by change x.val = i.val * (m+2) + 1; omega)
    rw [key]
    exact congrFun pad i
  let j : Fin m := ⟨x.val % (m+2) - 2,by omega⟩
  have key : x = ⟨i.val * (m+2) + 2 + j.val,by omega⟩ := by
    apply Fin.ext
    change x.val = i.val * (m+2) + 2 + (x.val % (m+2) - 2)
    omega
  rw [key]
  exact congrFun (congrArg Prod.snd (congrFun eq i)) j

theorem pack_card (m k : Nat) :
    Fintype.card (Fin (k*(m+2)) → E2) =
      Fintype.card (ProbeVector m k) * Fintype.card (Fin k → E2) := by
  unfold ProbeVector
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    probe_card,← pow_mul,← pow_add]
  congr 1
  ring


theorem combined_card {n : Nat} {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (proj : (Fin n → E2) → α) (bad : Finset (ChallengePair × α))
    (pad : (Fin n → E2) → β) (inj : Function.Injective (fun x => (proj x,pad x)))
    (size : Fintype.card α * Fintype.card β = Fintype.card (Fin n → E2))
    (price : Nat) (rate : density bad ≤ ProbePath.reserve price) :
    (window (combineFields proj) bad).card * 2^128 ≤ price * (2^128)^(n+2) := by
  refine window_card _ _ (fun x => pad (Fin.tail (Fin.tail x))) ?_ ?_ price rate
  · intro x y he
    obtain ⟨eq,hp⟩ := Prod.mk.inj he
    obtain ⟨head,tail⟩ := Prod.mk.inj eq
    have same : Fin.tail (Fin.tail x) = Fin.tail (Fin.tail y) := inj (Prod.ext tail hp)
    funext i
    cases i using Fin.cases with
    | zero => exact (Prod.mk.inj head).1
    | succ i =>
      cases i using Fin.cases with
      | zero => exact (Prod.mk.inj head).2
      | succ i => exact congrFun same i
  · rw [Fintype.card_prod,mul_assoc,size,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,pow_succ,pow_succ]
    ring


variable {k : Fin 3} (x : Position k → Word)

def seedWindow (Q : Wd E2 (univ.image x).card 4) (A : Nat) : Finset (Fin 30 → E2) :=
  window (packProbes 3 6) (bad (Charts.domain x) (Recovery.degree k) (path k) Q A)

theorem seed_card (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x)
    (Q : Wd E2 (univ.image x).card 4) (A : Nat) (ha : agreement k ≤ A) :
    (seedWindow x Q A).card * 2^128 ≤ Wire.seedPrice (tree k) * (2^128)^30 :=
  window_card _ _ _ (pack_inj 3 6) (pack_card 3 6).symm _ (seed_rate x hm hr Q A ha)

end
end Packed674.BEEP

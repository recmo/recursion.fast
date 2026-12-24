import PackedBEEPGridSteps
import PackedSchedule

-- The field-vector escape argument follows #901 BalancedProof7.
namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V Finset
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open Lvm6.Balanced.Adaptive (density)
open Packed674.Machine.Future (Draw)
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
noncomputable section

def phaseSamples {n : Nat} (x : Fin n → E) := (List.ofFn x).map Ev.sample

theorem samples_cons {n : Nat} (d : E) (x : Fin n → E) :
    phaseSamples (Fin.cons (α := fun _ => E) d x) = .sample d :: phaseSamples x := by
  simp only [phaseSamples,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.map_cons]

theorem phase_section {n : Nat} (A : Finset (Fin (n+1) → E)) :
    ∑ d : E, (univ.filter fun y : Fin n → E =>
        Fin.cons (α := fun _ => E) d y ∈ A).card = A.card := by
  let e : (E × (Fin n → E)) ≃ (Fin (n+1) → E) := Fin.consEquiv (fun _ => E)
  let f := fun x : Fin (n+1) → E => if x ∈ A then 1 else 0
  have eq := Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)
  rw [Fintype.sum_prod_type] at eq
  simpa only [e,f,← sum_filter,sum_const,smul_eq_mul,mul_one,
    filter_mem_eq_inter,univ_inter,Fin.consEquiv,Equiv.coe_fn_mk] using eq

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} {ε L T : ℝ≥0∞}
    (S : Spec P pre post ε L T)

def phaseFails (h : List Ev) (n : Nat) : Finset (Fin n → E) :=
  univ.filter fun x => P.after (h ++ phaseSamples x) ≠ none ∧
    S.V initial (h ++ phaseSamples x) = 1

theorem phase_mass (n : Nat) (h : List Ev) (hr : P.Reach initial h) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ n * ((phaseFails S h n).card : ℝ≥0∞) ≤ S.V initial h := by
  induction n generalizing h with
  | zero =>
    by_cases hv : S.V initial h = 1
    · rw [hv,pow_zero,one_mul]
      exact_mod_cast (card_le_univ (phaseFails S h 0)).trans (by simp [Fintype.card_fun])
    · simp [phaseFails,phaseSamples,hv]
  | succ n ih =>
    rw [← phase_section (phaseFails S h (n+1)),Nat.cast_sum,pow_succ',mul_assoc,Finset.mul_sum]
    by_cases hs : ∃ k, P.after h = some (.sample k)
    · obtain ⟨k,hk⟩ := hs
      refine le_trans (mul_le_mul_right ?_ _) (S.sample hr hk)
      apply sum_le_sum
      intro c _
      have eq : (univ.filter fun y : Fin n → E =>
          Fin.cons (α := fun _ => E) c y ∈ phaseFails S h (n+1)) =
          phaseFails S (h ++ [.sample c]) n := by
        ext y
        simp only [phaseFails,mem_filter,mem_univ,true_and,samples_cons,List.append_assoc,
          List.singleton_append]
      rw [eq]
      exact ih _ (.sample c hr hk)
    · have empty (c : E) : (univ.filter fun y : Fin n → E =>
          Fin.cons (α := fun _ => E) c y ∈ phaseFails S h (n+1)) = ∅ := by
        ext y
        simp only [phaseFails,mem_filter,mem_univ,true_and,samples_cons,VerifierProgram.after_append]
        cases he : P.after h with
        | none => simp
        | some q =>
          cases q <;> first | exact (hs ⟨_,he⟩).elim | simp [VerifierProgram.after]
      simp only [empty,card_empty,Nat.cast_zero,mul_zero,sum_const_zero,zero_le]
abbrev PhasePadding := Fin 8 → Fin UInt8.size

/-- Only the last eight bytes are independent padding for a full
cubic challenge. Its third limb includes the wire grinding word. -/
def phaseSplit (n : Nat) : Draw n ≃ (Fin n → E) × (Fin n → PhasePadding) :=
  Equiv.ofBijective (fun d => (chalOf ∘ d,fun i => (fun j : Fin 8 => ((d i)[24 + j.val]'(by omega)).toFin))) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b h
      obtain ⟨hc,ht⟩ := Prod.mk.inj h
      funext i
      exact chalOf_injective (Prod.ext (congrFun hc i) (congrFun ht i))
    · have h : Fintype.card Digest = Fintype.card E * Fintype.card PhasePadding := by
        rw [fintype_card_digest,LeanVM.Protocol.card_E]
        simp only [PhasePadding,Fintype.card_fun,Fintype.card_fin]
        decide +kernel
      rw [Fintype.card_prod,Fintype.card_fun (α := Fin n) (β := Digest),
        Fintype.card_fun (α := Fin n) (β := E),
        Fintype.card_fun (α := Fin n) (β := PhasePadding),h,mul_pow])

variable {n : Nat}

def phaseDraw (A : Finset (Fin n → E)) : Finset (Draw n) :=
  univ.filter fun d => chalOf ∘ d ∈ A

/-- Any event on the entire phase challenge vector has exactly the same
density under independent digest draws. -/
theorem phase_density (A : Finset (Fin n → E)) :
    density (phaseDraw A) = density A := by
  let pad := (univ : Finset (Fin n → PhasePadding))
  let e := Equiv.subtypeEquiv (phaseSplit n) (p := fun d => d ∈ phaseDraw A)
    (q := fun x => x ∈ A ×ˢ pad) (by
      intro d
      simp only [phaseDraw,mem_filter,mem_product,pad,mem_univ,true_and,and_true] <;> rfl)
  have size : (phaseDraw A).card = A.card * Fintype.card (Fin n → PhasePadding) := by
    rw [← Fintype.card_coe,Fintype.card_congr e,Fintype.card_coe,card_product,card_univ]
  rw [density,density,size,Fintype.card_congr (phaseSplit n),Fintype.card_prod,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero)]

theorem phase_density_ennreal (A : Finset (Fin n → E)) :
    (density (phaseDraw A) : ENNReal) =
      (Fintype.card E : ENNReal)⁻¹ ^ n * (A.card : ENNReal) := by
  have hn : (Fintype.card (Fin n → E) : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [phase_density,density,ENNReal.coe_div hn,ENNReal.coe_natCast,ENNReal.coe_natCast,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_eq_mul_inv,mul_comm,ENNReal.inv_pow]


end
end Packed674.BEEP.Grid

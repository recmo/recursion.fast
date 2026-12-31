import OpeningTrace76Risk

namespace Trial.Entry.Opening.Trace.Domain
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine BEEP ProbePath Packed674.Layer
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

-- One ambient table covers all possible arities m ≤ 6. The restriction
-- map onto m-bit indices is surjective, even for the constant lane.
abbrev Vector76 := (Fin 6 → Bool) → E2

variable {m d n marks bits : Nat}

def lane (h : m ≤ 6) (b : Fin 6 → Bool) (i : Fin m) := b (Fin.castLE h i)

theorem lane_onto (h : m ≤ 6) : Function.Surjective (lane h) := by
  intro b
  refine ⟨fun j => if hj : j.val < m then b ⟨j.val,hj⟩ else false, ?_⟩
  funext i
  simp [lane,i.isLt]

def coded (d : Nat) (h : m ≤ 6) (P : Tup E2 m) (i : Fin (d+1)) : Vector76 :=
  fun b => (P (lane h b)).coeff i.val

theorem coded_injective (h : m ≤ 6) {P Q : Tup E2 m} (hp : DegLE d P) (hq : DegLE d Q)
    (eq : coded d h P = coded d h Q) : P = Q := by
  funext b
  obtain ⟨a,rfl⟩ := lane_onto h b
  apply Polynomial.ext
  intro i
  by_cases hi : i < d+1
  · exact congrFun (congrFun eq ⟨i,hi⟩) a
  · have far : d < i := by omega
    rw [coeff_eq_zero_of_natDegree_lt ((hp _).trans_lt far),
        coeff_eq_zero_of_natDegree_lt ((hq _).trans_lt far)]

def evaluate (p : Fin (d+1) → Vector76) (x : K) := ∑ i, x^i.val • p i

theorem evaluate_coded (h : m ≤ 6) {P : Tup E2 m} (hp : DegLE d P)
    (w : Word) (b : Fin 6 → Bool) :
    evaluate (coded d h P) (wK w) b = (P (lane h b)).eval (embed w) := by
  let Q := P (lane h b)
  rw [evaluate,Finset.sum_apply,eval_eq_sum_range' (Nat.lt_succ_of_le (hp _)),
    ← Fin.sum_univ_eq_sum_range (fun i => Q.coeff i * (embed w) ^ i)]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,Algebra.smul_def,map_pow,mul_comm]
  rfl

def count (d marks : Nat) (x : Fin n → K) (D : Finset (Fin n)) (table : Fin n → Vector76) :=
  (univ.filter fun p : Fin (d+1) → Vector76 =>
    marks ≤ (D.filter fun j => evaluate p (x j) = table j).card).card

def over (d marks bits : Nat) (x : Fin n → K) :=
  ∃ D : Finset (Fin n), ∃ table : Fin n → Vector76, Set.InjOn x ↑D ∧
    2^bits < count d marks x D table

theorem marked_over {x : Fin n → Word} (h : Marked x d marks bits) :
    over d marks bits (wK ∘ x) := by
  obtain ⟨m,hm,P,W,D,S,inj,hit⟩ := h
  let table : Fin n → Vector76 := fun i b => W (lane hm b) i
  let U := univ.filter fun p : Fin (d+1) → Vector76 =>
    marks ≤ (D.filter fun j => evaluate p (wK (x j)) = table j).card
  refine ⟨D,table,fun i hi j hj e => inj hi hj (wK_inj.mp e),?_⟩
  have mem (t : Fin (2^bits+1)) : coded d hm (P t) ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,(hit t).2.2.1 ▸ ?_⟩
    refine card_le_card fun i hi => mem_filter.mpr ⟨(hit t).2.1 hi,?_⟩
    funext b
    rw [evaluate_coded hm (hit t).1,(hit t).2.2.2 _ hi]
  let e : Fin (2^bits+1) ↪ U :=
    ⟨fun t => ⟨_,mem t⟩,fun i j he => P.injective
      (coded_injective hm (hit i).1 (hit j).1 (congrArg Subtype.val he))⟩
  have big := Fintype.card_le_of_embedding e
  rw [Fintype.card_fin,Fintype.card_coe] at big
  exact big

end
end Trial.Entry.Opening.Trace.Domain

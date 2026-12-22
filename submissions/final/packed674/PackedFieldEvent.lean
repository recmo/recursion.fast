import PackedVectorRun

namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6.Balanced Wire
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 450000
set_option exponentiation.threshold 1024

variable {n : Nat}

def fieldEvent (price : Nat) (bad : Finset (Fin (n+1) → E2)) : Finset (Draw (n+1)) :=
  univ.filter fun x => ticket (x 0) < fee price ∧ (fun i => fieldOf (x i)) ∈ bad

theorem field_card_aux (price : Nat) (bad : Finset (Fin (n+1) → E2))
    (S : Finset (Draw (n+1)))
    (ok : ∀ x ∈ S, ticket (x 0) < fee price ∧ (fun i => fieldOf (x i)) ∈ bad) :
    S.card ≤ bad.card * fee price * (2^64 * (2^64 * 2^64)^n) := by
  have prop (x : ↥S) := ok x.val x.property
  let enc : ↥S → (↥bad × Fin (fee price)) × LatePoint.Coordinate ×
      (Fin n → LatePoint.Coordinate × LatePoint.Coordinate) :=
    fun x => ((⟨fun i => fieldOf (x.val i),(prop x).2⟩,⟨ticket (x.val 0),(prop x).1⟩),
      LatePoint.lanes (x.val 0) 3,fun i =>
        (LatePoint.lanes (x.val i.succ) 2,LatePoint.lanes (x.val i.succ) 3))
  have he : Function.Injective enc := by
    intro x y h
    apply Subtype.ext
    funext j
    have low : fieldOf (x.val j) = fieldOf (y.val j) := congrArg (fun z => z.1.1.val j) h
    cases j using Fin.cases with
    | zero =>
      exact fields_inj low (congrArg (fun z => z.1.2.val) h) (congrArg (fun z => z.2.1) h)
    | succ i =>
      have e := FE2.toE2_injective low
      apply LatePoint.lanes_injective
      funext a
      fin_cases a
      · rw [packed_word,packed_word]
        exact congrArg (fun w : FE2 => w.re.val.toBitVec.toFin) e
      · rw [packed_word,packed_word]
        exact congrArg (fun w : FE2 => w.im.val.toBitVec.toFin) e
      · exact congrArg (fun z => (z.2.2 i).1) h
      · exact congrArg (fun z => (z.2.2 i).2) h
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,LatePoint.Coordinate,
    Fintype.card_fin] using Fintype.card_le_of_injective enc he

theorem field_card (price : Nat) (bad : Finset (Fin (n+1) → E2)) :
    (fieldEvent price bad).card ≤ bad.card * fee price * (2^64 * (2^64 * 2^64)^n) :=
  field_card_aux price bad _ (fun _ hx => (mem_filter.mp hx).2)

theorem field_budget (price : Nat) (bad : Finset (Fin (n+1) → E2))
    (bound : bad.card * 2^128 ≤ price * (2^128)^(n+1)) :
    (fieldEvent price bad).card * 2^139 ≤ 1895 * 2^256 * (2^256)^n := by
  rw [pow_succ _ n,← mul_assoc] at bound
  have hb := Nat.le_of_mul_le_mul_right bound (by decide : 0 < 2^128)
  have fee_le : price * fee price ≤ 1895 * 2^53 := Nat.mul_div_le _ _
  have aux : bad.card * fee price ≤ 1895 * 2^53 * (2^128)^n :=
    (Nat.mul_le_mul_right _ hb).trans (by rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ fee_le)
  apply (Nat.mul_le_mul_right _ ((field_card price bad).trans (Nat.mul_le_mul_right _ aux))).trans
  rw [show (2:Nat)^64 * 2^64 = 2^128 by decide,show (2:Nat)^256 = 2^128 * 2^128 by decide,
    mul_pow]
  exact le_of_eq (by ring)
end
end Packed674.Machine.Future

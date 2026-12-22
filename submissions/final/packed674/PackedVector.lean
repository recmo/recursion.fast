import PackedSeparate

namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6.Balanced
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000

abbrev Draw (n : Nat) := Fin n → Digest

def Recorded (L : Log) (q : ByteArray) : {n : Nat} → Draw n → Prop
  | 0, _ => True
  | _+1, x => (q,x 0) ∈ L ∧ Recorded L (digestBytes (x 0)) (Fin.tail x)

-- Sections of a bad event after fixing its first digest (#901 CombinedCert).
def sectionAt {n : Nat} (A : Finset (Draw (n+1))) (d : Digest) : Finset (Draw n) :=
  univ.filter fun y => Fin.cons (α := fun _ => Digest) d y ∈ A

theorem section_sum {n : Nat} (A : Finset (Draw (n+1))) :
    ∑ d, (sectionAt A d).card = A.card := by
  let e : (Digest × Draw n) ≃ Draw (n+1) := Fin.consEquiv (fun _ => Digest)
  let f := fun x : Draw (n+1) => if x ∈ A then 1 else 0
  have eq := Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)
  rw [Fintype.sum_prod_type] at eq
  simpa only [e,f,sectionAt,← sum_filter,sum_const,smul_eq_mul,mul_one,
    filter_mem_eq_inter,univ_inter,Fin.consEquiv,Equiv.coe_fn_mk] using eq

def follow : {n : Nat} → Finset (Draw n) → Digest → Future
  | 0,A,_ => .done (decide (A.Nonempty))
  | _+1,A,d => .ask (digestBytes d) fun b => follow (sectionAt A b) b

def vector {n : Nat} (A : Finset (Draw (n+1))) (a : Digest) := follow (sectionAt A a) a

theorem follow_away {n : Nat} (A : Finset (Draw n)) (d : Digest) : Away (follow A d) := by
  induction n generalizing d with
  | zero => rw [follow,Away]; trivial
  | succ n ih => rw [follow,Away]; exact ⟨digest_away _,fun a => ih _ a⟩

theorem follow_mass {n : Nat} (A : Finset (Draw n)) (d : Digest) :
    (follow A d).risk * (2^256)^n = (A.card : ℝ≥0) := by
  induction n generalizing d with
  | zero =>
    have h : A.card ≤ 1 := (card_le_univ A).trans (by simp [Draw])
    by_cases ha : A.Nonempty
    · have h' := card_pos.mpr ha
      simp [follow,risk,ha,show A.card = 1 by omega]
    · simp [follow,risk,not_nonempty_iff_eq_empty.mp ha]
  | succ n ih =>
    rw [follow,risk,pow_succ _ n,mul_comm ((2^256 : ℝ≥0)^n),← mul_assoc,
      div_mul_cancel₀ _ (by norm_num),sum_mul]
    simp only [ih,← Nat.cast_sum,section_sum]

theorem vector_mass {n : Nat} (A : Finset (Draw (n+1))) :
    (∑ a, (vector A a).risk) * (2^256)^n = (A.card : ℝ≥0) := by
  rw [sum_mul]
  simp only [vector,follow_mass,← Nat.cast_sum,section_sum]

end
end Packed674.Machine.Future

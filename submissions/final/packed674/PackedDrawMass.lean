import PackedDrawRun
import PackedDrawHead

namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Layer
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 370000

def inside (S : Finset Nat) (ps : List Nat) := ∀ p ∈ ps, p ∈ S

def capacity (l : Layer) (m : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,k =>
    let used := min 6 (l.draws-k)
    (m*l.bucket)^used * 256^(32-5*used) * capacity l m n (k+6)

theorem supported_sum (S : Finset Digest) (f : Digest → ℝ≥0) (v : ℝ≥0)
    (h : ∀ a, f a ≤ if a ∈ S then v else 0) :
    ∑ a, f a ≤ S.card * v := by
  apply (sum_le_sum (s := univ) (fun a _ => h a)).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter]

theorem position_mem {l : Layer} {S : Finset Nat} {b : ByteArray} {n k : Nat}
    (h : inside S ((l.positions b n).take k)) :
    ∀ j < min n k, digit40 b j * l.count / 2^40 ∈ S := by
  intro j hj
  apply h
  have len : (l.positions b n).length = n := by simp [positions]
  refine List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take,len]; omega,?_⟩
  simp [List.getElem_take,positions,digit40]

theorem more_mass (l : Layer) (S : Finset Nat) (n : Nat) (d : Digest) (ps : List Nat) :
    (more l (inside S) n d ps).risk * (2^256)^n ≤
      if inside S (ps.take l.draws) then (capacity l S.card n ps.length : ℝ≥0) else 0 := by
  induction n generalizing d ps with
  | zero => simp only [more,risk,decide_eq_true_eq,pow_zero,mul_one,capacity,Nat.cast_one,le_refl]
  | succ n ih =>
    rw [more,risk,pow_succ _ n,mul_comm ((2^256 : ℝ≥0)^n),← mul_assoc,div_mul_cancel₀ _ (by norm_num),sum_mul]
    let r := min 6 (l.draws-ps.length)
    let T := l.block S r
    let C : ℝ≥0 := capacity l S.card n (ps.length+6)
    have step (b : Digest) :
        (more l (inside S) n b (ps ++ l.positions ⟨b.toArray⟩ 6)).risk * (2^256)^n ≤
        if inside S (ps.take l.draws) ∧ b ∈ T then C else 0 := by
      apply (ih b _).trans
      rw [List.take_append]
      split
      next h =>
        have left : inside S (ps.take l.draws) := fun p hp => h _ (List.mem_append_left _ hp)
        have right : inside S ((l.positions ⟨b.toArray⟩ 6).take (l.draws-ps.length)) :=
          fun p hp => h _ (List.mem_append_right _ hp)
        have hb : b ∈ T := mem_filter.mpr ⟨mem_univ _,position_mem right⟩
        rw [ite_eq_left (And.intro left hb)]
        simp [C,positions]
      next => exact zero_le
    split
    next yes =>
      apply (supported_sum T _ C (by simpa only [yes,true_and] using step)).trans
      have card := block_card l S r (by unfold r; omega)
      rw [capacity,Nat.cast_mul]
      exact mul_le_mul_left (by exact_mod_cast card : (T.card : ℝ≥0) ≤
        ((S.card*l.bucket)^r * 256^(32-5*r) : Nat)) C
    next no =>
      apply (sum_le_sum (s := univ) (fun b _ => step b)).trans
      simp [no]

end
end Packed674.Machine.Future

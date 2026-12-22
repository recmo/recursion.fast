import PackedBEEPBridge
import PackedBEEPSequence

-- The scalar unbatching argument is from #901 BalancedProof2.
namespace Lvm6.Balanced.Adaptive
open Lvm LeanVM.Parameters Polynomial Finset
open scoped Classical
noncomputable section
def batchPoly (v : Check → E2) : List Check → E2[X]
  | [] => 0
  | c::cs => C (v c) + X * batchPoly v cs

def batchWith (x : E2) (v : Check → E2) (cs : List Check) := C x + X * batchPoly v cs

theorem batch_strip {x : E2} {P : E2[X]} (h : C x + X * P = 0) : x = 0 ∧ P = 0 := by
  have e := congrArg (eval (0 : E2)) h
  simp at e
  simp [e] at h
  exact ⟨e,h⟩

theorem batch_zero {v : Check → E2} {cs : List Check} (h : batchPoly v cs = 0) :
    ∀ c ∈ cs, v c = 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [batchPoly] at h
    obtain ⟨a,b⟩ := batch_strip h
    exact List.forall_mem_cons.mpr ⟨a,ih b⟩

theorem batch_degree (x : E2) (v : Check → E2) (cs : List Check) :
    (batchWith x v cs).natDegree ≤ cs.length := by
  induction cs generalizing x with
  | nil => simp [batchWith,batchPoly]
  | cons c cs ih =>
    change (C x + X * batchWith (v c) v cs).natDegree ≤ cs.length + 1
    refine natDegree_add_le_of_degree_le ?_ ?_
    · simp
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; have := ih (v c); omega)

def batchBad (x : E2) (v : Check → E2) (cs : List Check) :=
  (batchWith x v cs).roots.toFinset

theorem batch_count (x : E2) (v : Check → E2) (cs : List Check) :
    (batchBad x v cs).card ≤ cs.length := by
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (batch_degree x v cs))

theorem batch_sound {r x : E2} {v : Check → E2} {cs : List Check}
    (outside : r ∉ batchBad x v cs) (eq : (batchWith x v cs).eval r = 0) :
    x = 0 ∧ ∀ c ∈ cs, v c = 0 := by
  have zero : batchWith x v cs = 0 := by
    by_contra hn
    exact outside (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr eq))
  obtain ⟨a,b⟩ := batch_strip zero
  exact ⟨a,batch_zero b⟩

theorem batch_sub (x y : E2) (v w : Check → E2) (cs : List Check) :
    batchWith (x-y) (fun c => v c - w c) cs = batchWith x v cs - batchWith y w cs := by
  induction cs generalizing x y with
  | nil => simp [batchWith,batchPoly]
  | cons c cs ih =>
    change C (x-y) + X * batchWith (v c - w c) (fun d => v d - w d) cs =
      (C x + X * batchWith (v c) v cs) - (C y + X * batchWith (w c) w cs)
    rw [ih,map_sub]
    ring

end
end Lvm6.Balanced.Adaptive

namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open Lvm6.Balanced.Adaptive Machine
open scoped Classical
noncomputable section

def switchBad (x : E2) (T : E2[X]) (ss : List Sample) : Finset E2 :=
  batchBad x (fun c => T.eval c.z.toE2 - c.target.toE2) ss

def switchEvent (x : E2) (T : E2[X]) (ss : List Sample) : Finset (Fin 1 → E2) :=
  (switchBad x T ss).image fun t _ => t

theorem switch_count (x : E2) (T : E2[X]) (ss : List Sample) (price : Nat) (hs : ss.length ≤ price) :
    (switchEvent x T ss).card * 2^128 ≤ price * (2^128)^1 := by
  rw [pow_one]
  exact Nat.mul_le_mul_right _ (card_image_le.trans ((batch_count _ _ _).trans hs))

theorem switch_clear {r x : E2} {T : E2[X]} {ss : List Sample}
    (outside : (fun _ => r) ∉ switchEvent x T ss)
    (eq : (batchWith x (fun c => T.eval c.z.toE2 - c.target.toE2) ss).eval r = 0) :
    x = 0 ∧ ∀ s ∈ ss, s.target.toE2 = T.eval s.z.toE2 := by
  have safe : r ∉ switchBad x T ss := fun h => outside (mem_image.mpr ⟨r,h,rfl⟩)
  obtain ⟨z,items⟩ := batch_sound safe eq
  exact ⟨z,fun s hs => (sub_eq_zero.mp (items s hs)).symm⟩

end
end Packed674.BEEP

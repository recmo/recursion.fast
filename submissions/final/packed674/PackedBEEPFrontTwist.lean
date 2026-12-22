import PackedBEEPFrontMLE

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

theorem repeat_step {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f (n+1) x = f (Nat.repeat f n x) := by
  rfl

theorem twist_zero (x : FE2) : (twist 0 x).toE2 = x.toE2 := rfl

theorem twist_step (x : FE2) (n : Nat) :
    (twist (n+1) x).toE2 = sigma (twist n x).toE2 := by
  rw [twist,repeat_step,twist_correct]; rfl

theorem power_apply {F : Type} [Field F] (s : F ≃+* F) (x : F) (k : Fin 4) :
    powers s k x = ![x,s x,s (s x),s (s (s x))] k := by fin_cases k <;> rfl

theorem repeat_spec {F A : Type} [Field F] (s : F ≃+* F) (f : A → A) (decode : A → F)
    (ok : ∀ a, decode (f a) = s (decode a)) (k : Fin 4) (x : A) :
    decode (Nat.repeat f k.val x) = powers s k (decode x) := by
  rw [power_apply]
  fin_cases k
  · rfl
  · exact ok x
  · change decode (f (f x)) = _
    rw [ok,ok]; rfl
  · change decode (f (f (f x))) = _
    rw [ok,ok,ok]; rfl

theorem twist_spec (k : Fin 4) (x : FE2) :
    (twist k.val x).toE2 = twists k x.toE2 :=
  repeat_spec sigma twist32 FE2.toE2 twist_correct k x

theorem power_inverse {F : Type} [Field F] (s : F ≃+* F) (four : ∀ x, s (s (s (s x))) = x)
    (k : Fin 4) (x : F) : powers s ⟨(4-k.val)%4,by omega⟩ x = (powers s k).symm x := by
  apply (powers s k).injective
  rw [RingEquiv.apply_symm_apply,power_apply,power_apply]
  fin_cases k <;> first | rfl | exact four x

theorem twist_inverse (k : Fin 4) (x : FE2) :
    (twist ((4-k.val)%4) x).toE2 = (twists k).symm x.toE2 :=
  (twist_spec ⟨(4-k.val)%4,by omega⟩ x).trans (power_inverse sigma sigma_four k _)

theorem kernel_twist (k : Fin 4) (xs : List FE2) (i : Nat) :
    kernel (xs.map (twist k.val)) i = twists k (kernel xs i) := by
  induction xs generalizing i with
  | nil => simp [kernel_empty]
  | cons x xs ih =>
    rw [List.map_cons,kernel_cons,kernel_cons,ih,twist_spec,map_mul]
    split <;> simp

theorem cube_twist (k : Fin 4) (j : Nat) :
    (cubePtF 7 j).map (twist k.val) = cubePtF 7 j := by
  rw [cubePtF,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  apply FE2.toE2_injective
  rw [Function.comp_apply,twist_spec]
  split <;> simp

end
end Packed674.BEEP

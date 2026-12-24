import PackedBEEPData
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future Wire
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

variable {L : Log} {q : ByteArray} {endState : Digest}

def flatten (u : Fin 6 → Draw 5) : Draw 30 := fun j =>
  u ⟨j.val/5,by omega⟩ ⟨j.val%5,by omega⟩

theorem pack_flatten (u : Fin 6 → Draw 5) (i : Fin 6) :
    packProbes 3 6 (Wire.fieldOf ∘ flatten u) i =
      (Wire.fieldOf (u i 0),fun j => Wire.fieldOf (u i ⟨2+j.val,by omega⟩)) := by
  refine Prod.ext ?_ ?_
  · change Wire.fieldOf (u ⟨(i.val * 5)/5,_⟩ ⟨(i.val * 5)%5,_⟩) = _
    congr 2 <;> apply Fin.ext <;> dsimp <;> omega
  · funext j
    change Wire.fieldOf (u ⟨(i.val * 5+2+j.val)/5,_⟩ ⟨(i.val * 5+2+j.val)%5,_⟩) = _
    congr 2 <;> apply Fin.ext <;> dsimp <;> omega

theorem join_five {n : Nat} {e : Digest} {ds : Draw 5} {xs : Draw (n+5)}
    (head : Finish L q e ds)
    (pref : ∀ i : Fin 5, xs ⟨i.val,by omega⟩ = ds i)
    (tail : Finish L (digestBytes e) endState (fun i : Fin n => xs ⟨5+i.val,by omega⟩)) :
    Finish L q endState xs := by
  simp only [Finish] at head ⊢
  obtain ⟨h0,h1,h2,h3,h4,last⟩ := head
  change digestBytes (ds 4) = digestBytes e at last
  rw [← last] at tail
  change (q,xs ⟨0,_⟩) ∈ L ∧ (digestBytes (xs ⟨0,_⟩),xs ⟨1,_⟩) ∈ L ∧
    (digestBytes (xs ⟨1,_⟩),xs ⟨2,_⟩) ∈ L ∧ (digestBytes (xs ⟨2,_⟩),xs ⟨3,_⟩) ∈ L ∧
    (digestBytes (xs ⟨3,_⟩),xs ⟨4,_⟩) ∈ L ∧
      Finish L (digestBytes (xs ⟨4,_⟩)) endState (fun i : Fin n => xs ⟨i.val+5,by omega⟩)
  have tail_eq : (fun i : Fin n => xs ⟨i.val+5,by omega⟩) =
      fun i : Fin n => xs ⟨5+i.val,by omega⟩ := by funext i; congr 1; apply Fin.ext; dsimp; omega
  have hp (j : Nat) (hj : j < 5) : xs ⟨j,by omega⟩ = ds ⟨j,hj⟩ := pref ⟨j,hj⟩
  rw [hp 0 (by decide),hp 1 (by decide),hp 2 (by decide),hp 3 (by decide),hp 4 (by decide),tail_eq]
  exact ⟨h0,h1,h2,h3,h4,tail⟩

theorem six_finish (u : Fin 6 → Draw 5) (e₀ e₁ e₂ e₃ e₄ : Digest)
    (h₀ : Finish L q e₀ (u 0))
    (h₁ : Finish L (digestBytes e₀) e₁ (u 1))
    (h₂ : Finish L (digestBytes e₁) e₂ (u 2))
    (h₃ : Finish L (digestBytes e₂) e₃ (u 3))
    (h₄ : Finish L (digestBytes e₃) e₄ (u 4))
    (h₅ : Finish L (digestBytes e₄) endState (u 5)) :
    Finish L q endState (flatten u) := by
  refine join_five (n := 25) h₀ (by intro i; fin_cases i <;> rfl) ?_
  refine join_five (n := 20) h₁ (by intro i; fin_cases i <;> rfl) ?_
  refine join_five (n := 15) h₂ (by intro i; fin_cases i <;> rfl) ?_
  refine join_five (n := 10) h₃ (by intro i; fin_cases i <;> rfl) ?_
  refine join_five (n := 5) h₄ (by intro i; fin_cases i <;> rfl) ?_
  convert h₅ using 1
  funext i
  fin_cases i <;> rfl

end
end Packed674.BEEP

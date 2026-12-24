import PackedBEEPSeeds

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 7000
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

variable {L : Log} {c t : Cursor}


def five (ds : Draw 30) (i : Fin 6) : Draw 5 := fun j =>
  ds ⟨i.val * 5 + j.val,by omega⟩

theorem five_flatten (u : Fin 6 → Draw 5) : five (flatten u) = u := by
  funext i j
  unfold five flatten
  congr 2 <;> dsimp <;> omega

def rawSamples (ds : Draw 30) : Array Packed674.Sample :=
  let f := sampleOf ∘ five ds
  #[f 0,f 1,f 2,f 3,f 4,f 5]

theorem seed_loop {q : ByteArray} {s₀ : Packed674.Sample} {d₀ : Draw 5}
    (start : Finish L q c.st d₀) (empty : c.pending = .empty) (head : axes4 s₀ = probeFull d₀) (exact₀ : s₀ = sampleOf d₀)
    {out : Array Packed674.Sample}
    (h : Success L (forIn [:5] #[s₀] seedStep) c out t) :
    ∃ ds : Draw 30, Finish L q t.st ds ∧ t.pending = .empty ∧ ds 0 = d₀ 0 ∧ out = rawSamples ds ∧
      ∀ i, fullRead out.toList (fullProbes (Wire.fieldOf ∘ ds) i) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  change Success L (forIn [0,1,2,3,4] #[s₀] seedStep) c out t at h
  rw [List.forIn_cons] at h
  obtain ⟨y₁,u₁,h₁,h⟩ := success_bind h
  obtain ⟨s₁,d₁,rfl,a₁,p₁,z₁,exact₁⟩ := one_seed empty h₁
  dsimp only at h
  rw [List.forIn_cons] at h
  obtain ⟨y₂,u₂,h₂,h⟩ := success_bind h
  obtain ⟨s₂,d₂,rfl,a₂,p₂,z₂,exact₂⟩ := one_seed p₁ h₂
  dsimp only at h
  rw [List.forIn_cons] at h
  obtain ⟨y₃,u₃,h₃,h⟩ := success_bind h
  obtain ⟨s₃,d₃,rfl,a₃,p₃,z₃,exact₃⟩ := one_seed p₂ h₃
  dsimp only at h
  rw [List.forIn_cons] at h
  obtain ⟨y₄,u₄,h₄,h⟩ := success_bind h
  obtain ⟨s₄,d₄,rfl,a₄,p₄,z₄,exact₄⟩ := one_seed p₃ h₄
  dsimp only at h
  rw [List.forIn_cons] at h
  obtain ⟨y₅,u₅,h₅,h⟩ := success_bind h
  obtain ⟨s₅,d₅,rfl,a₅,p₅,z₅,exact₅⟩ := one_seed p₄ h₅
  dsimp only at h
  rw [List.forIn_nil] at h
  obtain ⟨eq,eqt⟩ := pure_ok h
  subst out t
  let seq : Fin 6 → Draw 5 := ![d₀,d₁,d₂,d₃,d₄,d₅]
  have fin := six_finish seq c.st u₁.st u₂.st u₃.st u₄.st start a₁ a₂ a₃ a₄ a₅
  refine ⟨flatten seq,fin,p₅,rfl,?_,?_⟩
  · rw [rawSamples,five_flatten,exact₀,exact₁,exact₂,exact₃,exact₄,exact₅]
    rfl
  intro i
  rw [full_flatten]
  fin_cases i
  · exact ⟨s₀,by simp,head.symm⟩
  · exact ⟨s₁,by simp,z₁.symm⟩
  · exact ⟨s₂,by simp,z₂.symm⟩
  · exact ⟨s₃,by simp,z₃.symm⟩
  · exact ⟨s₄,by simp,z₄.symm⟩
  · exact ⟨s₅,by simp,z₅.symm⟩
end
end Packed674.BEEP

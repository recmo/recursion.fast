import PackedExtChainRound

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

def delta : Nat → Nat | 0 => 0 | 1 => 6 | 2 => 11 | _ => 15

def Captured (L : Log) (v : Proof) (p : Nat) (cs : Array (FE2 × FE2)) :=
  cs.size = 4 ∧ ∀ j : Fin 4, Queried L v (p+delta j.val) cs[j.val]!

variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}

theorem folds_trace {l : Layer} {cs : Array (FE2 × FE2)}
    {ss samples : Array Packed674.Sample} {y goal : FE2}
    (h : View π front v) (run : Success L (folds l samples goal) c (cs,ss,y) t)
    (low : 6360 ≤ o) (high : o+816 ≤ 17232)
    (fit : Fits p (four (o+1032))) (a : CursorAt L v π p o 0 c) :
    Captured L v p cs ∧ CursorAt L v π (p+17) (o+816) 0 t := by
  unfold four at fit
  have fit₀ : Fits p (draws (o+1032) 168 5) := fit.left.left.left
  have fit₁ : Fits (p+6) (draws (o+168+1032) 200 4) := by
    rw [show o+168+1032 = o+1032+168 by omega]; exact fit.left.left.right
  have fit₂ : Fits (p+11) (draws (o+368+1032) 216 3) := by
    rw [show o+368+1032 = o+1032+368 by omega]; exact fit.left.right
  have fit₃ : Fits (p+15) (draws (o+584+1032) 232 1) := by
    rw [show o+584+1032 = o+1032+584 by omega]; exact fit.right
  unfold folds at run
  obtain ⟨out,last,loop,ret⟩ := success_bind run
  change Success L (forIn (prices l) (#[],samples,goal,[:4]) roundStep) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨x₀,u,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,p₀,rfl,r₀,e₀,l₀,a₀⟩ := round_trace (j := 0) h h₀ rfl (by decide)
    low (by change o+168 ≤ _; omega) fit₀ a
  change CursorAt L v π (p+6) (o+168) 16 u at a₀
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₁,v₁,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,p₁,rfl,r₁,e₁,l₁,a₁⟩ := round_trace (j := 1) (b := 16) (o := o+168) h h₁ r₀
    (by decide) (by omega) (by change o+168+200 ≤ _; omega) fit₁ a₀
  change CursorAt L v π (p+11) (o+368) 16 v₁ at a₁
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₂,w,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,p₂,rfl,r₂,e₂,l₂,a₂⟩ := round_trace (j := 2) (b := 16) (o := o+368) h h₂ r₁
    (by decide) (by omega) (by change o+368+216 ≤ _; omega) fit₂ a₁
  change CursorAt L v π (p+15) (o+584) 16 w at a₂
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₃,f,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,p₃,rfl,_,e₃,l₃,a₃⟩ := round_trace (j := 3) (b := 16) (o := o+584) h h₃ r₂
    (by decide) (by omega) (by change o+584+232 ≤ _; omega) fit₃ a₂
  dsimp only at loop
  rw [List.forIn_nil] at loop
  have eq : cs = out.1 := congrArg Prod.fst (pure_ok ret).1
  rw [eq,(pure_ok ret).2,(pure_ok loop).1,(pure_ok loop).2,e₃,e₂,e₁,e₀]
  refine ⟨⟨rfl,?_⟩,a₃⟩
  intro j
  fin_cases j
  · exact l₀
  · exact l₁
  · exact l₂
  · exact l₃

end Packed674.Machine.Chain

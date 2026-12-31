import PublicRound76

namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Packed674.Wire
open Machine.Chain (draws four)
open _root_.Trial.Entry.Opening.Trace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

variable {L : Log} {c t : Cursor} {π front v : Proof}
    {cs : Pairs} {ss samples : Array Sample} {y goal : FE2}

theorem folds_first
    (h : View π front v) (run : Four L .first c t samples goal cs ss y)
    (fit : Fits 158 (firstBlock 4744)) (a : CursorAt L v π 158 4072 0 c) :
    Captured L v 0 cs ∧ CursorAt L v π 173 4920 0 t := by
  obtain ⟨x₁,x₂,x₃,x₄,u,w,r,h₀,h₁,h₂,h₃,out,_⟩ := run
  unfold firstBlock at fit
  have f₀ : Fits 158 (draws 4744 184 5) := fit.left.left.left
  obtain ⟨_,p₀,eq₀,r₁,e₀,q₀,a₁⟩ := round_trace (j := 0) (p := 158) (o := 4072) (b := 0)
    h h₀ rfl (by decide) (by decide) (by decide) f₀ a
  cases eq₀
  change CursorAt L v π 164 4256 16 u at a₁
  have f₁ : Fits 164 (draws 4928 216 4) := fit.left.left.right
  obtain ⟨_,p₁,eq₁,r₂,e₁,q₁,a₂⟩ := round_trace (j := 1) (p := 164) (o := 4256) (b := 16)
    h h₁ r₁ (by decide) (by decide) (by decide) f₁ a₁
  cases eq₁
  change CursorAt L v π 169 4472 16 w at a₂
  have f₂ : Fits 169 (draws 5144 232 1) := fit.left.right
  obtain ⟨_,p₂,eq₂,r₃,e₂,q₂,a₃⟩ := round_trace (j := 2) (p := 169) (o := 4472) (b := 16)
    h h₂ r₂ (by decide) (by decide) (by decide) f₂ a₂
  cases eq₂
  change CursorAt L v π 171 4704 0 r at a₃
  have f₃ : Fits 171 (draws 5376 216 1) := fit.right
  obtain ⟨_,p₃,eq₃,r₄,e₃,q₃,a₄⟩ := round_trace (j := 3) (p := 171) (o := 4704) (b := 0)
    h h₃ r₃ (by decide) (by decide) (by decide) f₃ a₃
  cases eq₃
  change CursorAt L v π 173 4920 0 t at a₄
  have eq : cs = x₄.1 := congrArg Prod.fst out
  rw [eq,e₃,e₂,e₁,e₀]
  refine ⟨⟨rfl,?_⟩,a₄⟩
  intro j
  fin_cases j
  · exact q₀
  · exact q₁
  · exact q₂
  · exact q₃

theorem folds_middle
    (h : View π front v) (run : Four L .middle c t samples goal cs ss y)
    (fit : Fits 208 (four 9392)) (a : CursorAt L v π 208 8720 0 c) :
    Captured L v 1 cs ∧ CursorAt L v π 225 9536 0 t := by
  obtain ⟨x₁,x₂,x₃,x₄,u,w,r,h₀,h₁,h₂,h₃,out,_⟩ := run
  unfold Machine.Chain.four at fit
  have f₀ : Fits 208 (draws 9392 168 5) := fit.left.left.left
  obtain ⟨_,p₀,eq₀,r₁,e₀,q₀,a₁⟩ := round_trace (j := 0) (p := 208) (o := 8720) (b := 0)
    h h₀ rfl (by decide) (by decide) (by decide) f₀ a
  cases eq₀
  change CursorAt L v π 214 8888 16 u at a₁
  have f₁ : Fits 214 (draws 9560 200 4) := fit.left.left.right
  obtain ⟨_,p₁,eq₁,r₂,e₁,q₁,a₂⟩ := round_trace (j := 1) (p := 214) (o := 8888) (b := 16)
    h h₁ r₁ (by decide) (by decide) (by decide) f₁ a₁
  cases eq₁
  change CursorAt L v π 219 9088 16 w at a₂
  have f₂ : Fits 219 (draws 9760 216 3) := fit.left.right
  obtain ⟨_,p₂,eq₂,r₃,e₂,q₂,a₃⟩ := round_trace (j := 2) (p := 219) (o := 9088) (b := 16)
    h h₂ r₂ (by decide) (by decide) (by decide) f₂ a₂
  cases eq₂
  change CursorAt L v π 223 9304 16 r at a₃
  have f₃ : Fits 223 (draws 9976 232 1) := fit.right
  obtain ⟨_,p₃,eq₃,r₄,e₃,q₃,a₄⟩ := round_trace (j := 3) (p := 223) (o := 9304) (b := 16)
    h h₃ r₃ (by decide) (by decide) (by decide) f₃ a₃
  cases eq₃
  change CursorAt L v π 225 9536 0 t at a₄
  have eq : cs = x₄.1 := congrArg Prod.fst out
  rw [eq,e₃,e₂,e₁,e₀]
  refine ⟨⟨rfl,?_⟩,a₄⟩
  intro j
  fin_cases j
  · exact q₀
  · exact q₁
  · exact q₂
  · exact q₃

theorem folds_last
    (h : View π front v) (run : Four L .last c t samples goal cs ss y)
    (fit : Fits 260 (four 13240)) (a : CursorAt L v π 260 12568 0 c) :
    Captured L v 2 cs ∧ CursorAt L v π 277 13384 0 t := by
  obtain ⟨x₁,x₂,x₃,x₄,u,w,r,h₀,h₁,h₂,h₃,out,_⟩ := run
  unfold Machine.Chain.four at fit
  have f₀ : Fits 260 (draws 13240 168 5) := fit.left.left.left
  obtain ⟨_,p₀,eq₀,r₁,e₀,q₀,a₁⟩ := round_trace (j := 0) (p := 260) (o := 12568) (b := 0)
    h h₀ rfl (by decide) (by decide) (by decide) f₀ a
  cases eq₀
  change CursorAt L v π 266 12736 16 u at a₁
  have f₁ : Fits 266 (draws 13408 200 4) := fit.left.left.right
  obtain ⟨_,p₁,eq₁,r₂,e₁,q₁,a₂⟩ := round_trace (j := 1) (p := 266) (o := 12736) (b := 16)
    h h₁ r₁ (by decide) (by decide) (by decide) f₁ a₁
  cases eq₁
  change CursorAt L v π 271 12936 16 w at a₂
  have f₂ : Fits 271 (draws 13608 216 3) := fit.left.right
  obtain ⟨_,p₂,eq₂,r₃,e₂,q₂,a₃⟩ := round_trace (j := 2) (p := 271) (o := 12936) (b := 16)
    h h₂ r₂ (by decide) (by decide) (by decide) f₂ a₂
  cases eq₂
  change CursorAt L v π 275 13152 16 r at a₃
  have f₃ : Fits 275 (draws 13824 232 1) := fit.right
  obtain ⟨_,p₃,eq₃,r₄,e₃,q₃,a₄⟩ := round_trace (j := 3) (p := 275) (o := 13152) (b := 16)
    h h₃ r₃ (by decide) (by decide) (by decide) f₃ a₃
  cases eq₃
  change CursorAt L v π 277 13384 0 t at a₄
  have eq : cs = x₄.1 := congrArg Prod.fst out
  rw [eq,e₃,e₂,e₁,e₀]
  refine ⟨⟨rfl,?_⟩,a₄⟩
  intro j
  fin_cases j
  · exact q₀
  · exact q₁
  · exact q₂
  · exact q₃

end Packed674.Columns14.PublicChain

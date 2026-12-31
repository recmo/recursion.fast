import OpeningTrace76Pairs

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Packed674 Packed674.Wire BEEP
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

def third (l : Layer) := if l == .first then 0 else 2

variable {L t : Log} {c w : Cursor} {l : Layer} {cs : Pairs} {target y : FE2}
    {ss samples : Array Packed674.Sample}

theorem third_step {s z : RState}
    (h : Success L (step l (priceAt l 2) s) c (.yield z) w)
    (range : s.2.2.2 = [2:4]) :
    ∃ e : Round (third l), RoundAt e L l (priceAt l 2) 2 c w s z ∧ w.pending.size ≤ 16 := by
  by_cases ne : l = .first
  · subst l
    obtain ⟨_,e,eq,a,_,empty⟩ := fixed h (j:=2) range (by decide) (by decide)
    cases eq
    exact ⟨e,a,by rw [empty]; decide⟩
  · obtain ⟨_,e,eq,a,_,size,_⟩ :=
      live h (j:=2) (m:=0) range (by decide) rfl (by cases l <;> first | contradiction | decide)
    cases eq
    rw [show third l = 2 by simp [third,ne]]
    exact ⟨e,a,size.le⟩

theorem block_track (h : Four L l c w samples target cs ss y) (start : Track L t c.st)
    (len : t.length = blockIndex l) (empty : c.pending = .empty) :
    ∃ u, Adds t u (rounds l) ∧ Track L u w.st ∧ w.pending = .empty ∧ PairsAt l u cs := by
  obtain ⟨x₁,x₂,x₃,x₄,c₁,c₂,c₃,h₀,h₁,h₂,h₃,cfg,_⟩ := h
  obtain ⟨_,e₀,he₀,a₀,_,size₀,_⟩ :=
    live h₀ (j:=0) (m:=2) rfl (by decide) rfl (by cases l <;> decide)
  cases he₀
  obtain ⟨_,e₁,he₁,a₁,_,size₁,_⟩ :=
    live h₁ (j:=1) (m:=1) a₀.next (by decide) rfl (by cases l <;> decide)
  cases he₁
  obtain ⟨e₂,a₂,size₂⟩ := third_step h₂ a₁.next
  obtain ⟨_,e₃,he₃,a₃,_,empty₃⟩ := fixed h₃ (j:=3) a₂.next (by decide) (by cases l <;> decide)
  cases he₃
  obtain ⟨_,u₀,g₀,t₀,p₀⟩ := round_track a₀ (by decide) start (by rw [empty]; decide)
  obtain ⟨_,u₁,g₁,t₁,p₁⟩ := round_track a₁ (by decide) t₀ size₀.le
  obtain ⟨_,u₂,g₂,t₂,p₂⟩ := round_track a₂ (by decide) t₁ size₁.le
  obtain ⟨_,u₃,g₃,t₃,p₃⟩ := round_track a₃ (by decide) t₂ size₂
  have eq : cs = x₄.1 := congrArg Prod.fst cfg
  refine ⟨u₃,?_,t₃,empty₃,?_⟩
  · rw [show rounds l = 6+5+(third l+2)+2 by cases l <;> decide]
    exact ((g₀.trans g₁).trans g₂).trans g₃
  intro u n g
  have b₀ := p₀ (g₁.trans (g₂.trans (g₃.trans g)))
  have b₁ := p₁ (g₂.trans (g₃.trans g))
  have b₂ := p₂ (g₃.trans g)
  have b₃ := p₃ g
  rw [g₂.len,g₁.len,g₀.len,len] at b₃
  rw [g₁.len,g₀.len,len] at b₂
  rw [g₀.len,len] at b₁
  rw [len] at b₀
  have eq₃ : blockIndex l + 6 + 5 + (third l + 2) =
      blockIndex l + (if l == .first then 13 else 15) := by cases l <;> rfl
  rw [eq₃] at b₃
  rw [challenges,b₀,b₁,b₂,b₃,eq,a₃.pair,a₂.pair,a₁.pair,a₀.pair]
  rfl

end
end Trial.Entry.Opening.Trace.Route

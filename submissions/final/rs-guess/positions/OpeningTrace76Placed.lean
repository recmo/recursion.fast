import OpeningTrace76RoundPlace
import OpeningTrace76Public

-- A public first block with a seventh seed sample and two fresh probes.
-- Middle and last blocks retain the staged six-seed BEEP.Block structure.
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Packed674 Packed674.BEEP Machine.Future Wire
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open Route

def ReadyAt (L : Log) (l : Layer) (c : Cursor) (root : Digest) :=
  ∃ t, t.length = blockIndex l ∧ Track L t c.st ∧ c.pending = .empty ∧ SeedSlot l t root

variable {L : Log} {c t : Cursor} {cs : Pairs} {ss samples : Array Packed674.Sample}
    {y target : FE2}

theorem Four.placeFirst
    (h : Four L .first c t samples target cs ss y) {root : Digest} (ready : ReadyAt L .first c root) (seg : Segment 35)
    (read : ∀ i, fullRead samples.toList (seven seg.fields i)) :
    ∃ b : First, b.seed = seg ∧ b.first.data.cs = samples.toList ∧ b.challenges = cs ∧
      b.last.out = ss.toList ∧ b.claim target.toE2 = y.toE2 ∧
      b.first.segment.Observed L (priceAt .first 0) ∧
      b.second.segment.Observed L (priceAt .first 1) ∧
      b.third.segment.Observed L (priceAt .first 2) ∧
      b.last.segment.Observed L (priceAt .first 3) ∧ b.placed L root c.st := by
  obtain ⟨x₁,x₂,x₃,x₄,u,v,w,h₀,h₁,h₂,h₃,cfg,_⟩ := h
  obtain ⟨z₀,e₀,he₀,a₀,f₀,sz₀,out₀⟩ :=
    live h₀ (j:=0) (m:=2) rfl (by decide) rfl (by decide)
  have eq₀ := ForInStep.yield.inj he₀
  subst z₀
  obtain ⟨z₁,e₁,he₁,a₁,f₁,sz₁,out₁⟩ :=
    live h₁ (j:=1) (m:=1) a₀.next (by decide) rfl (by decide)
  have eq₁ := ForInStep.yield.inj he₁
  subst z₁
  obtain ⟨z₂,e₂,he₂,a₂,f₂,sz₂⟩ :=
    fixed h₂ (j:=2) a₁.next (by decide) (by decide)
  have eq₂ := ForInStep.yield.inj he₂
  subst z₂
  obtain ⟨z₃,e₃,he₃,a₃,end₃,empty⟩ :=
    fixed h₃ (j:=3) a₂.next (by decide) (by decide)
  have eq₃ := ForInStep.yield.inj he₃
  subst z₃
  have eq : cs = x₄.1 := congrArg Prod.fst cfg
  have st : ss = x₄.2.1 := congrArg (fun z => z.2.1) cfg
  have et : y = x₄.2.2.1 := congrArg (fun z => z.2.2) cfg
  have probe : ∀ i, readAt e₀.data (packProbes 3 7 seg.fields i) := by
    intro i
    rw [readAt_iff,a₀.checks]
    exact seven_read (read i)
  have link₀ : Joined (m := 2) e₀ e₁ := by rw [Joined,a₁.checks]; exact f₀
  have link₁ : Joined (m := 1) e₁ e₂ := by rw [Joined,a₂.checks]; exact f₁
  have link₂ : e₃.data.cs = e₂.out := a₃.checks.trans f₂
  let b : First := ⟨seg,e₀,e₁,e₂,e₃,probe,link₀,link₁,link₂⟩
  refine ⟨b,rfl,a₀.checks,?_,?_,?_,a₀.seen,a₁.seen,a₂.seen,a₃.seen,?_⟩
  · rw [eq,a₃.pair,a₂.pair,a₁.pair,a₀.pair]; rfl
  · rw [st]; exact end₃.symm
  · rw [et,a₃.claim,a₂.claim,a₁.claim,a₀.claim]; rfl
  · obtain ⟨t,len,start,emp,slot⟩ := ready
    obtain ⟨p₀,t₀,_⟩ := a₀.location (by decide) start (.inl (by rw [emp]; rfl))
    obtain ⟨p₁,t₁,b₁⟩ := a₁.location (by decide) t₀ (.inr sz₀)
    obtain ⟨p₂,t₂,b₂⟩ := a₂.location (by decide) t₁ (.inr sz₁)
    obtain ⟨p₃,_,b₃⟩ := a₃.location (by decide) t₂ (.inl (by rw [sz₂]; rfl))
    exact ⟨t,start,len,slot,p₀,p₁,p₂,p₃,a₁.checks.trans (by rw [b₁,out₀]),a₂.checks.trans (by rw [b₂,out₁])⟩

theorem Four.placeLater {l : Layer} (ne : l ≠ .first)
    (h : Four L l c t samples target cs ss y) {root : Digest} (ready : ReadyAt L l c root) (seg : Segment 30)
    (read : ∀ i, fullRead samples.toList (fullProbes seg.fields i)) :
    ∃ b : Block, b.seed = seg ∧ b.first.data.cs = samples.toList ∧ b.challenges = cs ∧
      b.last.out = ss.toList ∧ b.claim target.toE2 = y.toE2 ∧
      b.first.segment.Observed L (priceAt l 0) ∧
      b.second.segment.Observed L (priceAt l 1) ∧
      b.third.segment.Observed L (priceAt l 2) ∧
      b.last.segment.Observed L (priceAt l 3) ∧ laterPlaced b L l root c.st := by
  obtain ⟨x₁,x₂,x₃,x₄,u,v,w,h₀,h₁,h₂,h₃,cfg,_⟩ := h
  obtain ⟨z₀,e₀,he₀,a₀,f₀,sz₀,out₀⟩ :=
    live h₀ (j:=0) (m:=2) rfl (by decide) rfl (by cases l <;> decide)
  have eq₀ := ForInStep.yield.inj he₀
  subst z₀
  obtain ⟨z₁,e₁,he₁,a₁,f₁,sz₁,out₁⟩ :=
    live h₁ (j:=1) (m:=1) a₀.next (by decide) rfl (by cases l <;> decide)
  have eq₁ := ForInStep.yield.inj he₁
  subst z₁
  obtain ⟨z₂,e₂,he₂,a₂,f₂,sz₂,out₂⟩ :=
    live h₂ (j:=2) (m:=0) a₁.next (by decide) rfl (by cases l <;> first | contradiction | decide)
  have eq₂ := ForInStep.yield.inj he₂
  subst z₂
  obtain ⟨z₃,e₃,he₃,a₃,end₃,empty⟩ :=
    fixed h₃ (j:=3) a₂.next (by decide) (by cases l <;> decide)
  have eq₃ := ForInStep.yield.inj he₃
  subst z₃
  have eq : cs = x₄.1 := congrArg Prod.fst cfg
  have st : ss = x₄.2.1 := congrArg (fun z => z.2.1) cfg
  have et : y = x₄.2.2.1 := congrArg (fun z => z.2.2) cfg
  have probe : ∀ i, readAt e₀.data (packProbes 3 6 seg.fields i) := by
    intro i
    rw [readAt_iff,a₀.checks]
    exact full_to_read (read i)
  have link₀ : Joined (m := 2) e₀ e₁ := by rw [Joined,a₁.checks]; exact f₀
  have link₁ : Joined (m := 1) e₁ e₂ := by rw [Joined,a₂.checks]; exact f₁
  have link₂ : Joined (m := 0) e₂ e₃ := by rw [Joined,a₃.checks]; exact f₂
  let b : Block := ⟨seg,e₀,e₁,e₂,e₃,probe,link₀,link₁,link₂⟩
  refine ⟨b,rfl,a₀.checks,?_,?_,?_,a₀.seen,a₁.seen,a₂.seen,a₃.seen,?_⟩
  · rw [eq,a₃.pair,a₂.pair,a₁.pair,a₀.pair]; rfl
  · rw [st]; exact end₃.symm
  · rw [et,a₃.claim,a₂.claim,a₁.claim,a₀.claim]; rfl
  · obtain ⟨t,len,start,emp,slot⟩ := ready
    obtain ⟨p₀,t₀,_⟩ := a₀.location (by decide) start (.inl (by rw [emp]; rfl))
    obtain ⟨p₁,t₁,b₁⟩ := a₁.location (by decide) t₀ (.inr sz₀)
    obtain ⟨p₂,t₂,b₂⟩ := a₂.location (by decide) t₁ (.inr sz₁)
    obtain ⟨p₃,_,b₃⟩ := a₃.location (by decide) t₂ (.inr sz₂)
    exact ⟨t,start,⟨len,slot,p₀,p₁,p₂,p₃,a₁.checks.trans (by rw [b₁,out₀]),a₂.checks.trans (by rw [b₂,out₁])⟩,
      a₃.checks.trans (by rw [b₃,out₂])⟩

end
end Trial.Entry.Opening.Trace

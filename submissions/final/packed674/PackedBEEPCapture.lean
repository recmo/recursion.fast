import PackedBEEPLast
import PackedBEEPForward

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

open Adaptive.DensePruning

def Block.Layout (b : Block) (L : Log) (c t : Cursor) (ss : Array Packed674.Sample) :=
  ∃ (u v w : Cursor) (s₁ s₂ s₃ : Array Packed674.Sample),
    b.first.Layout L 0 c u ss ∧ b.second.Layout L 1 u v s₁ ∧
    b.third.Layout L 2 v w s₂ ∧ b.last.Layout L 3 w t s₃ ∧
    u.pending.size = 16 ∧ v.pending.size = 16 ∧ w.pending.size = 16 ∧ t.pending = .empty ∧
    b.second.data.cs = b.first.out ++ [b.first.fresh u.pending] ∧
    b.third.data.cs = b.second.out ++ [b.second.fresh v.pending] ∧
    b.last.data.cs = b.third.out ++ [b.third.fresh w.pending]

def Block.claim (b : Block) (initial : E2) :=
  let step := fun {n : Nat} (e : Round n) σ => e.data.next σ (e.a.toE2,e.b.toE2)
  step b.last (step b.third (step b.second (step b.first initial)))

theorem endpoint_claim {k : Fin 3} (x : Position k → Word) (s : LayerState x 4) (b : Block) :
    (endpoint x s b).claim = b.claim s.claim := rfl

theorem capture {L : Log} {c t : Cursor} {k : Fin 3}
    {cs : Array (FE2 × FE2)} {ss samples : Array Packed674.Sample} {y target : FE2}
    (h : Success L (folds (Machine.tree k) samples target) c (cs,ss,y) t) (ha : Anchored L c.st)
    (seg : Segment 30) (seen : seg.Observed L (seedPrice (Machine.tree k)))
    (read : ∀ i, readIn samples.toList (packProbes 3 6 seg.fields i)) :
    ∃ b : Block, b.Observed L k ∧ b.Layout L c t samples ∧ b.seed = seg ∧
      b.first.data.cs = samples.toList ∧ b.challenges = cs ∧
      b.last.out = ss.toList ∧ b.claim target.toE2 = y.toE2 := by
  let l := Machine.tree k
  unfold folds at h
  obtain ⟨out,last,loop,ret⟩ := success_bind h
  change Success L (forIn (Wire.prices l) (#[],samples,target,[:4]) roundStep) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨x₀,u,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,e₀,rfl,a₀,f₀,p₀⟩ := live_round h₀ ha (j := 0) (m := 2) rfl (by decide) rfl
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₁,v,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,e₁,rfl,a₁,f₁,p₁⟩ := live_round h₁ (a₀.layout.finish.anchor a₀.layout.chain)
    (j := 1) (m := 1) a₀.next (by decide) rfl
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₂,w,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,e₂,rfl,a₂,f₂,p₂⟩ := live_round h₂ (a₁.layout.finish.anchor a₁.layout.chain)
    (j := 2) (m := 0) a₁.next (by decide) rfl
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₃,f,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,e₃,rfl,a₃,end₃,p₃⟩ := last_round h₃ (a₂.layout.finish.anchor a₂.layout.chain) a₂.next
  dsimp only at loop
  rw [List.forIn_nil] at loop
  obtain ⟨eqOut,eqLast⟩ := pure_ok loop
  subst out last
  have cfg := (pure_ok ret).1
  have eq : cs = s₃.1 := congrArg Prod.fst cfg
  have st : ss = s₃.2.1 := congrArg (fun z => z.2.1) cfg
  have et : y = s₃.2.2.1 := congrArg (fun z => z.2.2) cfg
  rw [(pure_ok ret).2,eq,st,et]
  have probe : ∀ i, readAt e₀.data (packProbes 3 6 seg.fields i) := by
    intro i
    rw [readAt_iff,a₀.checks]
    exact read i
  have first : Joined (m := 2) e₀ e₁ := by rw [Joined,a₁.checks]; exact f₀
  have second : Joined (m := 1) e₁ e₂ := by rw [Joined,a₂.checks]; exact f₁
  have third : Joined (m := 0) e₂ e₃ := by rw [Joined,a₃.checks]; exact f₂
  let b : Block := ⟨seg,e₀,e₁,e₂,e₃,probe,first,second,third⟩
  refine ⟨b,⟨seen,a₀.seen,a₁.seen,a₂.seen,a₃.seen⟩,
    ⟨u,v,w,_,_,_,a₀.layout,a₁.layout,a₂.layout,a₃.layout,p₀.1,p₁.1,p₂.1,p₃,
     a₁.checks.trans p₀.2,a₂.checks.trans p₁.2,a₃.checks.trans p₂.2⟩,rfl,a₀.checks,?_,end₃.symm,?_⟩
  · rw [a₃.pair,a₂.pair,a₁.pair,a₀.pair]; rfl
  · rw [a₃.claim,a₂.claim,a₁.claim,a₀.claim]; rfl

end
end Packed674.BEEP

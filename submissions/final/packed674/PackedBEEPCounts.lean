import PackedBEEPSeed
import PackedBEEPSwitch

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced
open Machine Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 7000
set_option maxHeartbeats 550000
open scoped Classical
noncomputable section

variable {L : Log} {c t : Cursor}

theorem seed_count (js : List Nat) (ss out : Array Packed674.Sample)
    (h : Success L (forIn js ss seedStep) c out t) : out.size = ss.size + js.length := by
  induction js generalizing c ss with
  | nil => rw [List.forIn_nil] at h; obtain ⟨rfl,_⟩ := pure_ok h; simp
  | cons j js ih =>
    rw [List.forIn_cons] at h
    obtain ⟨v,u,hv,rest⟩ := success_bind h
    unfold seedStep at hv
    obtain ⟨_,_,_,hv⟩ := success_bind hv
    obtain ⟨a,_,_,ret⟩ := success_bind hv
    obtain ⟨rfl,_⟩ := pure_ok ret
    rw [ih (ss.push a) rest,Array.size_push,List.length_cons]
    omega

theorem seed_size {l : Layer} {initial : Digest × Array Packed674.Sample}
    (h : Success L (Wire.seed l) c initial t) : initial.2.size = 6 := by
  unfold Wire.seed at h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨a,_,_,h⟩ := success_bind h
  obtain ⟨ss,_,loop,h⟩ := success_bind h
  obtain ⟨out,_,fields,ret⟩ := success_bind h
  obtain ⟨rfl,_⟩ := pure_ok ret
  change Success L (forIn [:5] #[a] seedStep) _ ss _ at loop
  change Success L (forIn [:6] ss putTarget) _ out _ at fields
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop fields
  have count := seed_count _ _ _ loop
  have eq := congrArg List.length (put_targets _ _ _ fields).2
  simp only [List.length_map,Array.length_toList] at eq
  change out.size = 6
  rw [eq,count]
  rfl

theorem evidence_count {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {ss out : Array Packed674.Sample}
    (ev : Evidence l root L cs poly ps c ss out) : out.size ≤ ss.size + ps.length := by
  induction ev with
  | done => simp
  | step _ _ _ _ ih =>
    unfold collect at ih
    split at ih <;> simp only [Array.size_push,List.length_cons] at * <;> omega

theorem round_count {j price : Nat} {s : RState} {out : ForInStep RState}
    (h : Success L (roundStep price s) c out t) (range : s.2.2.2 = [j:4]) (small : j < 4) :
    ∃ z, out = .yield z ∧ z.2.2.2 = [j+1:4] ∧ z.2.1.size = s.2.1.size + if j < 3 then 1 else 0 := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold roundStep at h
  simp only [nxt] at h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  by_cases lt : j < 3
  · rw [ite_eq_left lt] at h
    obtain ⟨_,_,_,h⟩ := success_bind h
    obtain ⟨_,_,_,h⟩ := success_bind h
    obtain ⟨_,_,_,ret⟩ := success_bind h
    obtain ⟨rfl,_⟩ := pure_ok ret
    exact ⟨_,rfl,rfl,by simp [lt]⟩
  · rw [ite_eq_right lt] at h
    obtain ⟨rfl,_⟩ := pure_ok h
    exact ⟨_,rfl,rfl,by simp [lt]⟩

theorem folds_count {l : Layer} {cs : Array (FE2 × FE2)} {ss samples : Array Packed674.Sample}
    {y target : FE2} (h : Success L (folds l samples target) c (cs,ss,y) t) :
    ss.size = samples.size + 3 := by
  unfold folds at h
  obtain ⟨out,last,loop,ret⟩ := success_bind h
  change Success L (forIn (Wire.prices l) (#[],samples,target,[:4]) roundStep) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨_,_,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,rfl,a₀,p₀⟩ := round_count h₀ (j:=0) rfl (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨_,_,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,rfl,a₁,p₁⟩ := round_count h₁ a₀ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨_,_,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,rfl,a₂,p₂⟩ := round_count h₂ a₁ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨_,_,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,rfl,_,p₃⟩ := round_count h₃ a₂ (by decide)
  dsimp only at loop
  rw [List.forIn_nil] at loop
  obtain ⟨rfl,_⟩ := pure_ok loop
  have st : ss = out.2.1 := congrArg (fun z => z.2.1) (pure_ok ret).1
  rw [st,p₃,p₂,p₁,p₀]
  rfl

theorem switch_price {l : Layer} {cs : Array (FE2 × FE2)} {ss samples : Array Packed674.Sample}
    {y target : FE2} (h : Success L (folds l samples target) c (cs,ss,y) t)
    (len : samples.size = 6) {root : Digest} {poly : Array FE2} {ps : List Nat}
    {u : Cursor} {rows : Array Packed674.Sample} (hp : ps.length = l.draws)
    (ev : Evidence l root L cs poly ps u #[] rows)
    (x : E2) (T : Polynomial E2) :
    (switchEvent x T (ss ++ rows).toList).card * 2^128 ≤ (9+l.draws) * (2^128)^1 := by
  apply switch_count
  have count := evidence_count ev
  simp only [Array.size_empty,hp] at count
  rw [Array.length_toList,Array.size_append,folds_count h,len]
  omega

end
end Packed674.BEEP

import PackedBEEPCounts

namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 550000
variable {L : Log} {c t : Cursor}

def termAction (alphas poly : Array FE2) (term : Term) (w : FE2) : Read (ForInStep FE2) :=
  pure (.yield (w + term.final alphas poly))

theorem term_sum {alphas poly : Array FE2} {xs : Array Term} {a b : FE2}
    (h : Success L (forIn xs a (termAction alphas poly)) c b t) :
    b.toE2 = a.toE2 + (xs.toList.map fun term => (term.final alphas poly).toE2).sum := by
  rw [← Array.forIn_toList] at h
  generalize xs.toList = ys at h ⊢
  induction ys generalizing c a with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨rfl,_⟩ := pure_ok h
    simp
  | cons y ys ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step,u,hu,rest⟩ := success_bind h
    unfold termAction at hu
    obtain ⟨rfl,_⟩ := pure_ok hu
    dsimp only at rest
    rw [ih rest,List.map_cons,List.sum_cons,FE2.toE2_add,add_assoc]

theorem stages_required {target : FE2} {initial : Digest × Array Sample} {sizes : Array Nat} {eq : Equation}
    (h : Success L (opening target initial) c (sizes,eq) t) :
    ∃ answers u v a b z i j k, Success L (takeBytes 48) c answers u ∧
      Success L (group 4) u eq.lambda v ∧
      Success L (stage .first (initial,initialTarget target
        (Array.ofFn fun i : Fin 3 => readE answers (16*i.val)) eq.lambda,#[],#[],#[],#[])) v (.yield a) i ∧
      Success L (stage .middle a) i (.yield b) j ∧
      Success L (stage .last b) j (.yield z) k ∧
      sizes = z.2.2.1 ∧ eq.alphas = z.2.2.2.1 ∧ eq.poly = z.2.2.2.2.2.extract 0 128 ∧
      eq.required.toE2 = z.2.1.toE2 + (z.2.2.2.2.1.toList.map fun term =>
        (term.final z.2.2.2.1 z.2.2.2.2.2).toE2).sum := by
  unfold opening at h
  obtain ⟨answers,u,hu,h⟩ := success_bind h
  obtain ⟨mix,v,hv,h⟩ := success_bind h
  obtain ⟨endState,k,loop,h⟩ := success_bind h
  obtain ⟨last,w,get,h⟩ := success_bind h
  obtain ⟨_,_,guarded,h⟩ := success_bind h
  obtain ⟨req,_,lastLoop,ret⟩ := success_bind h
  change some (some k,k) = some (some last,w) at get
  cases get
  change Success L (forIn [Layer.first,.middle,.last] (initial,initialTarget target
    (Array.ofFn fun i : Fin 3 => readE answers (16*i.val)) mix,#[],#[],#[],#[]) stage) v endState k at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x,i,hi,loop⟩ := success_bind loop
  obtain ⟨a,rfl⟩ := stage_yields hi
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x,j,hj,loop⟩ := success_bind loop
  obtain ⟨b,rfl⟩ := stage_yields hj
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x,f,hf,loop⟩ := success_bind loop
  obtain ⟨z,rfl⟩ := stage_yields hf
  dsimp only at loop
  rw [List.forIn_nil] at loop
  obtain ⟨rfl,rfl⟩ := pure_ok loop
  have e := (pure_ok ret).1
  cases e
  exact ⟨answers,u,v,a,b,_,i,j,_,hu,hv,hi,hj,hf,rfl,rfl,rfl,term_sum lastLoop⟩

end Packed674.Wire

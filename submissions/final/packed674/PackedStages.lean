import PackedEntry

namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 550000

abbrev State := (Digest × Array Sample) × FE2 × Array Nat × Array FE2 × Array Term × Array FE2

def stage (l : Layer) (s : State) : Read (ForInStep State) := do
  let mut next := s.1
  let mut t := s.2.1
  let mut sizes := s.2.2.1
  let mut alphas := s.2.2.2.1
  let mut terms := s.2.2.2.2.1
  let mut poly := s.2.2.2.2.2
  let (root,samples) := next
  let (cs,ss,y) ← folds l samples t
  t := y
  alphas := alphas ++ cs.map Prod.fst
  let high ← takeBytes (if l == .last then 2112 else 64)
  if l == .last then
    poly := Array.ofFn fun i : Fin 132 => readE high (16*i.val)
    guard (ss.all (fun s => terminalCheck s poly))
  else
    next ← seed (if l == .first then .middle else .last)
  let (bytes,rows) ← authenticate l root cs poly
  sizes := sizes.push bytes
  if l != .last then
    let r ← group (9+l.draws)
    let mut power := r
    let tail := Array.ofFn fun i : Fin 4 => readE high (16*i.val)
    for s in ss ++ rows do
      let bits := if l == .first then 15 else 11
      t := t + power * (s.target + overflow (factors s.z) bits tail)
      terms := terms.push ⟨s.z,power,bits-7⟩
      power := power * r
  return .yield (next,t,sizes,alphas,terms,poly)

variable {L : Log} {c t : Cursor}

theorem stage_yields {l : Layer} {s : State} {out : ForInStep State}
    (h : Success L (stage l s) c out t) : ∃ v, out = .yield v := by
  rcases s with ⟨⟨root,samples⟩,target,sizes,alphas,terms,poly⟩
  unfold stage at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨high,v,read,h⟩ := success_bind h
  dsimp only at h
  split at h <;> obtain ⟨_,_,_,h⟩ := success_bind h <;>
    obtain ⟨⟨bytes,rows⟩,_,_,h⟩ := success_bind h <;> dsimp only at h <;> split at h
  all_goals
    try
      obtain ⟨_,_,_,h⟩ := success_bind h
      obtain ⟨_,_,_,h⟩ := success_bind h
    exact ⟨_,(pure_ok h).1⟩

theorem stages {target : FE2} {initial : Digest × Array Sample} {sizes : Array Nat} {eq : Equation}
    (h : Success L (opening target initial) c (sizes,eq) t) :
    ∃ answers u v a b z i j k, Success L (takeBytes 48) c answers u ∧
      Success L (group 4) u eq.lambda v ∧
      Success L (stage .first (initial,initialTarget target
        (Array.ofFn fun i : Fin 3 => readE answers (16*i.val)) eq.lambda,#[],#[],#[],#[])) v (.yield a) i ∧
      Success L (stage .middle a) i (.yield b) j ∧
      Success L (stage .last b) j (.yield z) k ∧
      sizes = z.2.2.1 ∧ eq.alphas = z.2.2.2.1 ∧ eq.poly = z.2.2.2.2.2.extract 0 128 ∧
      k.k = pathStart ∧ k.path = k.pi.size := by
  unfold opening at h
  obtain ⟨answers,u,hu,h⟩ := success_bind h
  obtain ⟨mix,v,hv,h⟩ := success_bind h
  obtain ⟨endState,k,loop,h⟩ := success_bind h
  obtain ⟨last,w,get,h⟩ := success_bind h
  obtain ⟨_,_,guarded,h⟩ := success_bind h
  obtain ⟨_,_,_,ret⟩ := success_bind h
  change some (some k,k) = some (some last,w) at get
  cases get
  have stop : k.k = pathStart ∧ k.path = k.pi.size := by
    by_contra hn
    simp only [guard,hn,ite_false] at guarded
    cases guarded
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
  exact ⟨answers,u,v,a,b,_,i,j,_,hu,hv,hi,hj,hf,rfl,rfl,rfl,stop⟩

end Packed674.Wire

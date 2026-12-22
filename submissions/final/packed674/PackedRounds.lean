import PackedStep

namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine LeanVM.Parameters Finset
open scoped Classical
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 440000

abbrev RState := Array (FE2 × FE2) × Array Sample × FE2 × Std.Legacy.Range

def roundStep (price : Nat) (x : RState) : Read (ForInStep RState) := do
  let mut cs := x.1
  let mut ss := x.2.1
  let mut t := x.2.2.1
  match Std.Stream.next? x.2.2.2 with
  | none => return .done x
  | some (j,r) =>
    let v ← takeBytes ((10+j)*16)
    let a ← group price
    let d ← advance
    let b := readE ⟨d.toArray⟩ 0
    cs := cs.push (a,b)
    t := updateTarget t a b (Array.ofFn fun i : Fin 4 => readE v (16*i.val))
    ss := ss.mapIdx fun i s => s.step a b (readE v (64+16*i))
    if j < 3 then
      let fresh ← advance
      let s ← sample (readE ⟨fresh.toArray⟩ 0) (3-j)
      let y ← field
      ss := ss.push { s with target := y }
    return .yield (cs,ss,t,r)

def LoggedPair (L : Log) (price : Nat) (ab : FE2 × FE2) :=
  ∃ q a b, Chain L q ∧ (q,a) ∈ L ∧ (digestBytes a ++ ByteArray.empty,b) ∈ L ∧
    ticket a < fee price ∧ fieldOf a = ab.1.toE2 ∧ fieldOf b = ab.2.toE2

theorem LoggedPair.charge {L : Log} {price : Nat} {ab : FE2 × FE2}
    (h : LoggedPair L price ab) (bad : Finset (E2 × E2))
    (hit : (ab.1.toE2,ab.2.toE2) ∈ bad) :
    ∃ q a b, Chain L q ∧ (q,a) ∈ L ∧ (digestBytes a ++ ByteArray.empty,b) ∈ L ∧
      (a,b) ∈ pairCharge price bad := by
  obtain ⟨q,a,b,hq,ha,hb,paid,e,f⟩ := h
  exact ⟨q,a,b,hq,ha,hb,by simp [pairCharge,paid,e,f,hit]⟩

variable {L : Log} {c t : Cursor}

theorem round_run {price j : Nat} {s : RState} {out : ForInStep RState}
    (run : Success L (roundStep price s) c out t) (ha : Anchored L c.st)
    (range : s.2.2.2 = [j:4]) (small : j < 4) :
    ∃ z ab, out = .yield z ∧ z.2.2.2 = [j+1:4] ∧ z.1 = s.1.push ab ∧
      LoggedPair L price ab ∧ Anchored L t.st ∧ t.pi = c.pi ∧
      t.k = c.k + ((10+j)*16+8+(if j < 3 then 16 else 0)) ∧ (j = 3 → t.pending = .empty) := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold roundStep at run
  simp only [nxt] at run
  obtain ⟨v,u,hu,run⟩ := success_bind run
  obtain ⟨a,w,hw,run⟩ := success_bind run
  obtain ⟨d,r,hd,run⟩ := success_bind run
  obtain ⟨_,_,_,rfl⟩ := take_ok hu
  obtain ⟨_,hm,paid,eq,hp,hk,he⟩ := group_ok hw
  obtain ⟨mem,rfl⟩ := advance_ok hd
  rw [he] at mem
  have chain := ha.extend (c.pending ++ v ++ c.pi.extract (c.k+(10+j)*16) (c.k+(10+j)*16+8))
  have aw : Anchored L w.st := ⟨_,chain,hm⟩
  have ad : Anchored L d := ⟨_,aw.extend _,mem⟩
  have pair : LoggedPair L price (a,readE ⟨d.toArray⟩ 0) := ⟨_,_,_,chain,hm,mem,paid,eq,rfl⟩
  split at run
  next lt =>
    obtain ⟨f,b,hb,run⟩ := success_bind run
    obtain ⟨x,e,hx,run⟩ := success_bind run
    obtain ⟨y,p,hy,ret⟩ := success_bind run
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨ah,_,empty⟩ := advance_chain ad hb
    obtain ⟨ax,px,kx,_⟩ := sample_run hx ah empty
    rw [(advance_ok hb).2] at px kx
    unfold field at hy
    obtain ⟨_,_,read,ret⟩ := success_bind hy
    rw [(pure_ok ret).2,(take_ok read).2.2.2]
    refine ⟨_,_,rfl,rfl,rfl,pair,ax,px.trans hp,?_,by omega⟩
    dsimp at kx hk ⊢
    rw [kx,hk,ite_eq_left lt]; omega
  next ge =>
    obtain ⟨rfl,rfl⟩ := pure_ok run
    refine ⟨_,_,rfl,rfl,rfl,pair,ad,hp,?_,fun _ => rfl⟩
    dsimp at hk ⊢
    rw [hk,ite_eq_right ge]; omega

def priceAt (l : Layer) (j : Nat) := (prices l)[j]!

theorem price_list (l : Layer) :
    (prices l).toList = [priceAt l 0,priceAt l 1,priceAt l 2,priceAt l 3] := by
  cases l <;> decide

theorem folds_run {l : Layer} {cs : Array (FE2 × FE2)} {ss samples : Array Sample} {y target : FE2}
    (h : Success L (folds l samples target) c (cs,ss,y) t) (ha : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ t.k = c.k+816 ∧ t.pending = .empty ∧ cs.size = 4 ∧
    ∀ j : Fin 4, LoggedPair L (priceAt l j.val) cs[j.val]! := by
  unfold folds at h
  obtain ⟨out,last,loop,ret⟩ := success_bind h
  change Success L (forIn (prices l) (#[],samples,target,[:4]) roundStep) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨x₀,u,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,p₀,rfl,r₀,e₀,l₀,a₀,b₀,k₀,_⟩ := round_run h₀ ha (j := 0) rfl (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₁,v,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,p₁,rfl,r₁,e₁,l₁,a₁,b₁,k₁,_⟩ := round_run h₁ a₀ r₀ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₂,w,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,p₂,rfl,r₂,e₂,l₂,a₂,b₂,k₂,_⟩ := round_run h₂ a₁ r₁ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₃,f,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,p₃,rfl,_,e₃,l₃,a₃,b₃,k₃,empty⟩ := round_run h₃ a₂ r₂ (by decide)
  dsimp only at loop
  rw [List.forIn_nil] at loop
  have eq : cs = out.1 := congrArg Prod.fst (pure_ok ret).1
  rw [eq,(pure_ok ret).2,(pure_ok loop).1,(pure_ok loop).2,e₃,e₂,e₁,e₀]
  refine ⟨a₃,b₃.trans (b₂.trans (b₁.trans b₀)),?_,empty rfl,rfl,?_⟩
  · rw [k₃,k₂,k₁,k₀]; rfl
  · intro j
    fin_cases j
    · exact l₀
    · exact l₁
    · exact l₂
    · exact l₃

end Packed674.Wire

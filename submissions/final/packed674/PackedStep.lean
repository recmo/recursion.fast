import PackedStages

namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 470000

def combine (l : Layer) (high : ByteArray) (r : FE2) (s : Sample)
    (acc : FE2 × Array Term × FE2) : Read (ForInStep (FE2 × Array Term × FE2)) := do
  let bits := if l == .first then 15 else 11
  let tail := Array.ofFn fun i : Fin 4 => readE high (16*i.val)
  return .yield (acc.1 + acc.2.2 * (s.target + overflow (factors s.z) bits tail),
    acc.2.1.push ⟨s.z,acc.2.2,bits-7⟩,acc.2.2 * r)

variable {L : Log} {c t : Cursor} {s z : State}

theorem transition {l : Layer} (ne : l ≠ .last)
    (h : Success L (stage l s) c (.yield z) t) :
    ∃ cs ss y u high v w bytes rows a r b acc,
      Success L (folds l s.1.2 s.2.1) c (cs,ss,y) u ∧
      Success L (takeBytes 64) u high v ∧
      Success L (seed (if l == .first then .middle else .last)) v z.1 w ∧
      Success L (authenticate l s.1.1 cs s.2.2.2.2.2) w (bytes,rows) a ∧
      Success L (group (9+l.draws)) a r b ∧
      Success L (forIn (ss ++ rows) (y,s.2.2.2.2.1,r) (combine l high r)) b acc t ∧
      z.2 = (acc.1,s.2.2.1.push bytes,s.2.2.2.1 ++ cs.map Prod.fst,acc.2.1,s.2.2.2.2.2) := by
  rcases s with ⟨⟨root,samples⟩,target,sizes,alphas,terms,poly⟩
  unfold stage at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨high,v,read,h⟩ := success_bind h
  have neq : (l == .last) = false := beq_eq_false_iff_ne.mpr ne
  simp only [neq,bne,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at read h
  obtain ⟨next,w,seeded,h⟩ := success_bind h
  obtain ⟨⟨bytes,rows⟩,a,auth,h⟩ := success_bind h
  obtain ⟨r,b,grouped,h⟩ := success_bind h
  obtain ⟨acc,f,loop,h⟩ := success_bind h
  obtain ⟨he,rfl⟩ := pure_ok h
  cases he
  exact ⟨cs,ss,y,u,high,v,w,bytes,rows,a,r,b,acc,fold,read,seeded,auth,grouped,loop,rfl⟩

theorem terminal (h : Success L (stage .last s) c (.yield z) t) :
    ∃ cs ss y u high v bytes rows,
      Success L (folds .last s.1.2 s.2.1) c (cs,ss,y) u ∧
      Success L (takeBytes 2112) u high v ∧
      z.2.2.2.2.2 = Array.ofFn (fun i : Fin 132 => readE high (16*i.val)) ∧
      (∀ a ∈ ss, terminalCheck a z.2.2.2.2.2 = true) ∧
      Success L (authenticate .last s.1.1 cs z.2.2.2.2.2) v (bytes,rows) t ∧
      z = (s.1,y,s.2.2.1.push bytes,s.2.2.2.1 ++ cs.map Prod.fst,s.2.2.2.2.1,z.2.2.2.2.2) := by
  rcases s with ⟨⟨root,samples⟩,target,sizes,alphas,terms,poly⟩
  unfold stage at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨high,v,read,h⟩ := success_bind h
  simp only [beq_self_eq_true,bne,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] at read h
  obtain ⟨_,q,hg,h⟩ := success_bind h
  obtain ⟨⟨bytes,rows⟩,a,auth,h⟩ := success_bind h
  obtain ⟨he,rfl⟩ := pure_ok h
  cases he
  unfold guard at hg
  split at hg
  next ok =>
    obtain ⟨_,rfl⟩ := pure_ok hg
    refine ⟨cs,ss,y,u,high,_,bytes,rows,fold,read,rfl,?_,auth,rfl⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hx
    exact Array.all_eq_true.mp ok i hi
  next => cases hg

end Packed674.Wire

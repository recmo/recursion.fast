import PackedBEEPSix
import PackedBEEPJointPrice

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

variable {L : Log} {c t : Cursor}

def axes4 (s : Packed674.Sample) : Probe 4 := (s.z.toE2,axes 4 s.weights)
def probeFull (d : Draw 5) : Probe 4 :=
  (Wire.fieldOf (d 0),Fin.cons (Wire.fieldOf (d 1)) fun j => Wire.fieldOf (d ⟨2+j.val,by omega⟩))

def fullRead (cs : List Packed674.Sample) (p : Probe 4) :=
  ∃ s ∈ cs, p = axes4 s

theorem full_to_read {cs : List Packed674.Sample} {fields : Fin 30 → E2} {i : Fin 6}
    (h : fullRead cs (fullProbes fields i)) : readIn cs (packProbes 3 6 fields i) := by
  obtain ⟨s,hs,eq⟩ := h
  refine ⟨s,hs,Prod.ext ?_ ?_⟩
  · simpa only [fullProbes,axes4] using congrArg Prod.fst eq
  · simpa only [fullProbes,axes4,axes,Fin.tail_cons] using congrArg Fin.tail (congrArg Prod.snd eq)

theorem full_flatten (u : Fin 6 → Draw 5) (i : Fin 6) :
    fullProbes (Wire.fieldOf ∘ flatten u) i = probeFull (u i) := by
  have one : packPadding 3 6 (Wire.fieldOf ∘ flatten u) i = Wire.fieldOf (u i 1) := by
    change Wire.fieldOf (u ⟨(i.val * 5+1)/5,_⟩ ⟨(i.val * 5+1)%5,_⟩) = _
    congr 2 <;> apply Fin.ext <;> dsimp <;> omega
  rw [fullProbes,probeFull,pack_flatten,one]

def sampleOf (d : Draw 5) : Packed674.Sample := ⟨val (d 0),List.ofFn (val ∘ Fin.tail d),0⟩

theorem sample5 {q : ByteArray} {z : FE2} {s : Packed674.Sample}
    (mem : (q,c.st) ∈ L) (empty : c.pending = .empty) (he : Wire.fieldOf c.st = z.toE2)
    (run : Success L (Wire.sample z 4) c s t) :
    ∃ ds : Draw 5, Finish L q t.st ds ∧ t.pending = .empty ∧
      axes4 s = probeFull ds ∧ ds 0 = c.st ∧ s = sampleOf ds := by
  obtain ⟨d,h,emp,zs,ws,zero⟩ := BEEP.sample empty run
  refine ⟨consDraw c.st d,finish_cons mem h,emp,?_,rfl,?_⟩
  case refine_2 =>
    have e : z = val c.st := FE2.toE2_injective he.symm
    rw [sampleOf,consDraw,Fin.cons_zero,Fin.tail_cons,← e,← ws,← zs,← zero]
  rw [axes4,probeFull,zs,ws,← he]
  refine Prod.ext rfl ?_
  change axes 4 (List.ofFn (val ∘ d)) = _
  rw [axes]
  apply congrArg₂ Fin.cons
  · rw [List.ofFn_succ,List.headD_cons]
    rfl
  funext j
  rw [axis_val]
  have idx : (⟨2+j.val,by omega⟩ : Fin 5) = j.succ.succ := Fin.ext (by simp; omega)
  rw [idx,consDraw,Fin.cons_succ]

def seedStep (_ : Nat) (ss : Array Packed674.Sample) : Read (ForInStep (Array Packed674.Sample)) := do
  let d ← Wire.advance
  let s ← Wire.sample (val d) 4
  return .yield (ss.push s)

theorem one_seed {ss : Array Packed674.Sample} {out : ForInStep (Array Packed674.Sample)}
    {j : Nat} (empty : c.pending = .empty) (h : Success L (seedStep j ss) c out t) :
    ∃ s ds, out = .yield (ss.push s) ∧ Finish L (digestBytes c.st) t.st ds ∧
      t.pending = .empty ∧ axes4 s = probeFull ds ∧ s = sampleOf ds := by
  unfold seedStep at h
  obtain ⟨d,u,hd,h⟩ := success_bind h
  obtain ⟨s,w,hs,ret⟩ := success_bind h
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨mem,rfl⟩ := advance_ok hd
  rw [empty,ByteArray.append_empty] at mem
  obtain ⟨ds,fin,emp,axis,_,exactSample⟩ := sample5 (c := {c with st := d,pending := .empty}) (z := val d) mem rfl rfl hs
  exact ⟨s,ds,rfl,fin,emp,axis,exactSample⟩

end
end Packed674.BEEP

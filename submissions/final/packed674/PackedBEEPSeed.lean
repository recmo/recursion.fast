import PackedBEEPTargets
import PackedBEEPCapture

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

theorem preserved (ss : Array Packed674.Sample) (j : Nat) (y : FE2) :
    (ss.modify j fun s => {s with target := y}).toList.map axes4 = ss.toList.map axes4 := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_map,Array.getElem_toList,Array.getElem_toList,
    Array.getElem_modify]
  split <;> rfl

theorem put_targets (js : List Nat) (ss out : Array Packed674.Sample)
    (h : Success L (forIn js ss putTarget) c out t) :
    t.st = c.st ∧ out.toList.map axes4 = ss.toList.map axes4 := by
  induction js generalizing c ss with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨rfl,rfl⟩ := pure_ok h
    exact ⟨rfl,rfl⟩
  | cons j js ih =>
    rw [List.forIn_cons] at h
    obtain ⟨v,u,hv,h⟩ := success_bind h
    unfold putTarget at hv
    obtain ⟨y,e,hy,ret⟩ := success_bind hv
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    unfold Wire.field at hy
    obtain ⟨bs,a,ha,ret⟩ := success_bind hy
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨_,_,_,rfl⟩ := take_ok ha
    obtain ⟨same,eq⟩ := ih _ h
    exact ⟨same,eq.trans (preserved _ _ _)⟩

theorem seed_capture {l : Layer} {initial : Digest × Array Packed674.Sample}
    (h : Success L (Wire.seed l) c initial t) (ha : Anchored L c.st) :
    ∃ seg : Segment 30, seg.Observed L (seedPrice l) ∧ seg.query = Wire.seedQuery c ∧
      Machine.Chain L seg.query ∧ Finish L seg.query t.st seg.draw ∧
      initial.2 = seedSamples seg.draw t.pending ∧
      ∀ i, fullRead initial.2.toList (fullProbes seg.fields i) := by
  unfold Wire.seed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,h⟩ := success_bind h
  obtain ⟨s,w,hs,h⟩ := success_bind h
  obtain ⟨ss,r,loop,h⟩ := success_bind h
  obtain ⟨out,last,fields,ret⟩ := success_bind h
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨_,hm,paid,eq,_,_,empty⟩ := group_ok hz
  have mem : (Wire.seedQuery c,v.st) ∈ L := by simpa only [Wire.seedQuery,Nat.add_assoc] using hm
  obtain ⟨d₀,start,ew,head,first,raw⟩ := sample5 (c := v) (z := z) mem empty eq hs
  obtain ⟨ds,fin,empty,initialFact,raws,read⟩ := seed_loop start ew head raw loop
  change Success L (forIn [:6] ss putTarget) r out t at fields
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at fields
  obtain ⟨st,targets⟩ := put_targets _ _ _ fields
  obtain ⟨buf,pending,exactTargets⟩ := targets_exact _ _ _ fields
  rw [empty,ByteArray.empty_append] at pending
  rw [st]
  refine ⟨⟨Wire.seedQuery c,ds⟩,⟨fin.record,?_⟩,rfl,ha.extend _,fin,?_,?_⟩
  · change ticket (ds 0) < fee (seedPrice l)
    rw [initialFact,first]
    cases l <;> exact paid
  · rw [pending,exactTargets,raws]
    rfl
  · intro i
    obtain ⟨s,hs,eq⟩ := read i
    have mem : axes4 s ∈ out.toList.map axes4 := targets.symm ▸ List.mem_map_of_mem hs
    obtain ⟨a,ma,e⟩ := List.mem_map.mp mem
    exact ⟨a,ma,eq.trans e.symm⟩

end
end Packed674.BEEP

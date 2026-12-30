import PrivateExecuted

-- Seed observations from SharedTrail.
namespace Packed674.BEEP.TrialProof
open RecursionFast Lvm Packed674.Wire Packed674.Columns14
variable {L : Log} {c t : Cursor}
theorem seed_logged {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (Trial.trialSeed l) c initial t) :
    c.k + 40 ≤ c.pi.size ∧ ∃ i : Nat, ∃ d, L[i]? = some (seedQuery c,d) ∧ ticket d < fee (Trial.seedPrice l) := by
  unfold Trial.trialSeed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,_⟩ := success_bind h
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨hn,mem,pass,_⟩ := group_ok hz
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨by simpa only [Nat.add_assoc] using hn,i,v.st,?_,?_⟩
  · simpa only [seedQuery,Nat.add_assoc] using hi
  · cases l <;> exact pass

theorem seed_root {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (Trial.trialSeed l) c initial t) : initial.1 = seedRoot c := by
  unfold Trial.trialSeed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨ss,v,_,h⟩ := success_bind h
  have eq := (take_ok hcap).2.1
  change some (some ((Vector.ofFn fun i : Fin 32 => cap[i.val]!),ss),v) = some (some initial,t) at h
  have e := Option.some.inj (congrArg Prod.fst (Option.some.inj h))
  exact (congrArg Prod.fst e).symm.trans (by rw [eq]; rfl)

end Packed674.BEEP.TrialProof

-- Adapted from SharedBytes. The verifier restores 96 header bytes before decoding.
namespace Packed674.Columns14.JointInput
open RecursionFast Lvm Packed674.Wire Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {pi logical : Proof} {k : Fin 3}

def Slices (pi logical : Proof) := 19638 ≤ pi.size ∧ PrivateEntry.sameSlices pi logical = true

theorem Slices.eq (h : Slices pi logical) (k : Fin 3) :
    pi.extract (rootOffset k) (rootOffset k+32) = logical.extract (rootOffset k+96) (rootOffset k+96+32) ∧
    (k = 2 ∨ PrivateEntry.highSlice pi k = logical.extract (highOffset k+96) (highOffset k+96+64)) := by
  have ok := h.2
  simp only [PrivateEntry.sameSlices,PrivateEntry.slice,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ok k (List.mem_finRange k)
theorem high_view (k : Fin 3) (i : Nat) (hi : i < 4) (hp : 19638 ≤ pi.size) :
    readE (PrivateEntry.highSlice pi k) (16*i) = highDatum pi k i := by
  have len : highOffset k + 64 ≤ pi.size := le_trans (by fin_cases k <;> decide) hp
  unfold PrivateEntry.highSlice highDatum
  dsimp only
  by_cases mode : k = 0 ∧ PrivatePrefix.literalFlag pi ≠ 0
  · rw [ite_eq_left mode]
    let first := pi.extract (highOffset k) (highOffset k+48)
    let last := ByteArray.mk (Array.replicate 16 0)
    have n : first.size = 48 := by unfold first; rw [ByteArray.size_extract]; omega
    have m : last.size = 16 := rfl
    have t : (first ++ last).size = 64 := by rw [ByteArray.size_append,n,m]
    by_cases endWord : i = 3
    · subst i
      rw [ite_eq_left ⟨mode.1,mode.2,rfl⟩]
      have tail := readE_slice (first ++ last) 48 64 0 t.ge (by decide)
      rw [Lvm6.CompactB.ByteArray.extract_append_right_exact _ _ _ _ (by omega),n] at tail
      change readE (last.extract 0 16) 0 = readE (first ++ last) 48 at tail
      rw [← m,ByteArray.extract_zero_size] at tail
      exact tail.symm.trans (show readE last 0 = 0 by decide +kernel)
    · rw [ite_eq_right (fun h => endWord h.2.2)]
      have start := readE_slice (first ++ last) 0 48 (16*i) (by omega) (by omega)
      rw [Lvm6.CompactB.ByteArray.extract_append_left_exact _ _ _ _ n.ge,Nat.zero_add] at start
      have initialSlice : first.extract 0 48 = first := by rw [← n,ByteArray.extract_zero_size]
      rw [initialSlice] at start
      exact start.symm.trans (readE_slice pi (highOffset k) (highOffset k+48)
        (16*i) (by omega) (by omega))
  · rw [ite_eq_right mode,ite_eq_right (fun h => mode ⟨h.1,h.2.1⟩)]
    exact readE_slice pi (highOffset k) _ _ len (by omega)

theorem restored_high (h : Slices pi logical) (k : Fin 3) (early : k ≠ 2) :
    HighBytes k pi (BEEP.highFour (logical.extract (highOffset k+96) (highOffset k+96+64))) := by
  rw [← (h.eq k).2.resolve_left early]
  refine ⟨le_trans (by fin_cases k <;> decide) h.1,h.1,?_⟩
  intro i hi
  rw [highCount,ite_eq_right early] at hi
  unfold highE BEEP.highFour
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn,high_view k i hi h.1]

theorem restored_root (h : Slices pi logical) (u : Cursor)
    (hu : u.pi = logical) (off : u.k = rootOffset k+96) :
    RootBytes k pi (seedRoot u) := by
  refine ⟨⟨{u with pi := pi,k := rootOffset k},rfl,rfl,?_,?_⟩⟩
  · change rootOffset k + 32 ≤ pi.size
    exact le_trans (by fin_cases k <;> decide) h.1
  · simp only [seedRoot,hu,off,(h.eq k).1]
end Packed674.Columns14.JointInput

namespace Packed674.Columns14.Trial
open RecursionFast Lvm Lvm.FS Packed674.Wire Machine Machine.PolyLog
open Reader (PartialOpening rawTail tailPoly)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {L : Log} {i j c t : Cursor} {s z : PartialOpening} {k next : Fin 3}
  {e : BEEP.Early} {π logical : Proof}
theorem EarlyAt.layout (h : EarlyAt L k next s z i j c t e)
    (restore : JointInput.Slices π logical) (a : Anchored L c.st)
    (file : c.pi = logical) (offset : c.k + 816 = JointInput.highOffset k+96)
    (early : k ≠ 2) (link : JointInput.highOffset k + 64 = JointInput.rootOffset next) :
    JointInput.HighBytes k π e.tail ∧ JointInput.RootBytes next π z.next.1 ∧
    t.pi = logical ∧ Anchored L t.st ∧ t.k = c.k + (if k = 0 then 4872 else 4104) := by
  obtain ⟨u,v,fold,read,seed⟩ := h.link
  obtain ⟨au,pu,ku,_⟩ := BEEP.TrialProof.folds_run fold.run a
  obtain ⟨_,high,_,hv⟩ := take_ok read
  have off : u.k = JointInput.highOffset k+96 := ku.trans offset
  have fv : v.pi = logical := by rw [hv]; exact pu.trans file
  have ov : v.k = JointInput.rootOffset next+96 := by rw [hv]; dsimp; omega
  have root := JointInput.restored_root restore v fv ov
  rw [← BEEP.TrialProof.seed_root seed.source.1] at root
  obtain ⟨aw,pw,kw,_⟩ := BEEP.TrialProof.seed_run seed.source.1 seed.source.2
  obtain ⟨_,mem,_,_,pt,kt,_⟩ := group_ok h.group
  refine ⟨?_,root,?_,⟨_,h.auth.finish.extend _,mem⟩,?_⟩
  · have hi := JointInput.restored_high restore k early
    rw [pu,file,off] at high
    unfold BEEP.Early.tail BEEP.highFour
    rw [high]
    exact hi

  · obtain ⟨n,auth⟩ := h.auth.run
    have ne : (tree k == .last) = false := by fin_cases k <;> first | decide | contradiction
    rw [pt,← fv,← pw]
    exact (SharedChain.counters ne h.auth.anchor ⟨_,h.auth.mem,auth⟩).1
  · obtain ⟨n,auth⟩ := h.auth.run
    rw [hv] at kw
    change e.request.cursor.k = u.k + 64 + 136 at kw
    have ne : (tree k == .last) = false := by fin_cases k <;> first | decide | contradiction
    have step := (SharedChain.counters ne h.auth.anchor ⟨_,h.auth.mem,auth⟩).2.1
    fin_cases k
    · change e.groupStart.k = e.request.cursor.k + 8 + 15*256 at step
      change t.k = c.k + 4872
      omega
    · change e.groupStart.k = e.request.cursor.k + 8 + 12*256 at step
      change t.k = c.k + 4104
      omega
    · contradiction
structure Bytes (L : Log) (π : Proof) (initial : Digest × Array Sample) (e : BEEP.Execution) : Prop where
  root₀ : JointInput.RootBytes 0 π initial.1
  root₁ : JointInput.RootBytes 1 π e.a.1.1
  root₂ : JointInput.RootBytes 2 π e.b.1.1
  high₀ : JointInput.HighBytes 0 π e.first.tail
  high₁ : JointInput.HighBytes 1 π e.middle.tail
  high₂ : Source 2 π L e.poly

theorem Run.layout {initial : Digest × Array Sample} {target : FE2} {eq : Equation}
    {exec : BEEP.Execution} (clean : ¬FullBad L) (h : Run (π.extract tokenAt (tokenAt+32)) L i j c target initial eq exec)
    (restore : JointInput.Slices π logical) (seed : BEEP.TrialProof.Seeded L 0 initial i j)
    (fi : i.pi = logical) (oi : i.k = 3864)
    (a : Anchored L c.st) (file : c.pi = logical) (offset : c.k = 4000) :
    Bytes L π initial exec := by
  have root := JointInput.restored_root (k := 0) restore i fi oi
  rw [← BEEP.TrialProof.seed_root seed.source.1] at root
  obtain ⟨_,_,_,hu⟩ := take_ok h.answers
  obtain ⟨_,mem,_,_,pv,kv,_⟩ := group_ok h.mix
  have au : Anchored L exec.u.st := by rw [hu]; exact a
  have av : Anchored L exec.v.st := ⟨_,au.extend _,mem⟩
  rw [hu] at pv kv
  change exec.v.k = c.k + 48 + 8 at kv
  obtain ⟨x,y,m,n,ex,ey,first,middle,last⟩ := h.stages
  obtain ⟨high₀,root₁,pw,aw,kw⟩ := first.layout restore av (pv.trans file)
    (by change _ = 4872; omega) (by decide) rfl
  change exec.i.k = exec.v.k + 4872 at kw
  obtain ⟨high₁,root₂,pz,az,kz⟩ := middle.layout restore aw pw
    (by change _ = 9744; omega) (by decide) rfl
  change exec.j.k = exec.i.k + 4104 at kz

  obtain ⟨d,ss,high,raw,v,fold,read,cur,logged,_,poly,_⟩ := last.fold
  refine ⟨root,by rw [ex]; exact root₁,by rw [ey]; exact root₂,high₀,high₁,?_⟩
  unfold BEEP.Execution.poly
  rw [poly]
  have source := Internal.source_tail (le_trans (by decide) restore.1) clean logged
  rw [Source,ite_eq_left rfl] at source ⊢
  obtain ⟨len,nd,j,sz,tok,data⟩ := source
  refine ⟨len,nd,j,sz,tok,fun i hi => (data i hi).trans ?_⟩
  unfold highE tailPoly terminalPad rawTail
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; omega),Array.getElem_ofFn]
  simp only [hi,ite_true]
end Packed674.Columns14.Trial

namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.Bip Lvm.FS Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
attribute [local irreducible] Internal.verify layout Internal.unpack Internal.expand
  Internal.frontClaim Internal.capture SharedChain.stage

theorem accepted_inputs {vk c : Digest} {pi : Proof} {L : Log}
    (hb : Lvm6.Cert.isB pi = true) (accepted : (dispatch vk c pi).runLog L = some true)
    (clean : ¬FullBad L) :
    19638 ≤ pi.size ∧ ∃ initial e, Trial.Bytes L pi initial e ∧
      Input.TrialCaptured c pi L e ∧ LoadedChallenges c pi L e := by
  obtain ⟨_,_,valid,ok⟩ := terminal_accepted hb accepted
  obtain ⟨len,logical,front,a,st,u,initial,last,r,eq,e,dec,exp,_,_,_,_,anchor,
    seeded,_,_,al,_,_,_,_,_,run,_,_,history,loads,_⟩ := executed valid ok clean
  have slices : JointInput.Slices pi logical := ⟨len,(layout_spec valid dec exp).2.2⟩
  obtain ⟨_,pu,ku,_⟩ := BEEP.TrialProof.seed_run seeded anchor
  exact ⟨len,initial,e,Trial.Run.layout clean run slices ⟨seeded,anchor⟩ rfl rfl al pu ku,
    history,loads⟩

end Packed674.Columns14.PrivateEntry

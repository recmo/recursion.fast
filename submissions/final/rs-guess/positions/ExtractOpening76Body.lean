import ExtractOpening76Tape

namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000


theorem plan_cost (b : Bool) : sizeIR (plan b).code ≤ 24600 := by
  have n : ((fields b).map recoveryCount).sum ≤ 24518 := by cases b <;> decide +kernel
  have h := (patchShared_static 461).2.2.2.1
  change sizeIR (.seq (recoverList (fields b).zipIdx) (patchShared 461)) ≤ 24600
  rw [sizeIR,size_recoverList]
  have eq : ((fields b).zipIdx.map (fun x => recoveryCount x.1)) = (fields b).map recoveryCount := by
    change List.map (recoveryCount ∘ Prod.fst) _ = _
    rw [← List.map_map,List.zipIdx_map_fst]
  rw [eq]
  omega

attribute [local irreducible] fields

def marker : XIR := recoverWord (64*470+63) 1 rE
def body : XIR := .seq marker (.ite rE (plan true).code (plan false).code)

theorem body_static : WF body ∧ NoLoopT body ∧ hasOut body = false ∧
    sizeIR body ≤ 49300 ∧ ∀ t, cost body t ≤ 72200 := by
  have h : WF marker ∧ NoLoopT marker ∧ hasOut marker = false ∧ sizeIR marker ≤ 90 := by
    exact ⟨recoverWord_wf _ _ _ (by decide),recoverWord_noLoop ..,by decide,by decide⟩
  obtain ⟨a,b,c,_,e⟩ := (plan true).resources
  obtain ⟨f,g,h',_,j⟩ := (plan false).resources
  have ea : ∀ t, cost (plan true).code t ≤ 72119 := e
  have ja : ∀ t, cost (plan false).code t ≤ 72119 := j
  have x := plan_cost true
  have y := plan_cost false
  refine ⟨⟨h.1,by simp [WF,a,f]⟩,⟨h.2.1,by simp [NoLoopT,b,g]⟩,?_,?_,?_⟩
  · simp [body,hasOut,h.2.2.1,c,h']
  · simp only [body,sizeIR]; omega
  · intro t
    have q : cost marker t ≤ 31 := recoverWord_cost ..
    have := ea t
    have := ja t
    simp only [body,cost]
    omega

theorem marker_sem (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) :
    let I := (extractorInput c p L).toArray
    let u := semXIR I marker s
    semXIR I body s = semXIR I (plan (short p)).code u := by
  let I := (extractorInput c p L).toArray
  let u := semXIR I marker s
  have eq : rd u.M rE = toWord (extractBitsNat p (64*470+63) 1) := by
    rw [show rd u.M rE = _ from recoverWord_reads I s (64*470+63) 1 hs (by decide)]
    unfold I
    rw [restored_slot_bits c p L hp _ _ (by decide)]
    simp only [inflateWord,ite_eq_right (by decide : (1:Nat) ≠ 65),ofLE_putLE64]
    apply BitVec.eq_of_toNat_eq
    simp [toWord]
  change (if rd u.M rE = 0 then semXIR I (plan false).code u else semXIR I (plan true).code u) = _
  rw [eq,short]
  have low : extractBitsNat p (64*470+63) 1 < 2 ^ 64 := by
    unfold extractBitsNat; dsimp only; omega
  have test : toWord (extractBitsNat p (64*470+63) 1) = 0 ↔ extractBitsNat p (64*470+63) 1 = 0 := by
    constructor
    · intro h
      exact (toNat_toWord low).symm.trans (congrArg BitVec.toNat h)
    · intro h; rw [h]; rfl
  by_cases z : extractBitsNat p (64*470+63) 1 = 0
  · rw [ite_eq_left (test.mpr z),z]; rfl
  · rw [ite_eq_right (mt test.mp z),show (extractBitsNat p (64*470+63) 1 != 0) = true by simp [z]]

theorem body_read (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 1757 ≤ s.M.size) :
    let v := semXIR (extractorInput c p L).toArray body s
    (∀ j < 1757, rd v.M (denseBase+j) = (packBytes (tape (bare p)).data.toList).getD j 0) ∧
    ∀ z, regs ≤ z → (z < denseBase ∨ denseBase + 1757 ≤ z) → rd v.M z = rd s.M z := by
  let I := (extractorInput c p L).toArray
  let u := semXIR I marker s
  have hu : Inv u.M := inv_sem I body_static.1.1 hs
  have zu : denseBase + 1757 ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  dsimp only
  rw [marker_sem c p L s hp hs,tape_bare p hp]
  exact ⟨fun _ h => plan_words c p L u hp hu zu h,fun z hr hn =>
    (plan_frame (short p) I u hu zu z hr hn).trans
      (hframeK I marker s (recoverWord_lo _ _) z hr)⟩

end Packed674.Columns14.PublicPrefix

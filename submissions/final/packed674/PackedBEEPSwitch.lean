import PackedBEEPMix
import PackedStep

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Polynomial Finset
open Machine Machine.Future Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def highFour (b : ByteArray) := Array.ofFn fun i : Fin 4 => readE b (16*i.val)

def groupSeg (c t : Cursor) : Segment 1 :=
  ⟨digestBytes c.st ++ (c.pending ++ c.pi.extract c.k (c.k+8)),fun _ => t.st⟩

variable {L : Log} {c t : Cursor} {r : FE2}

theorem group_observed {price : Nat} (h : Success L (group price) c r t) :
    (groupSeg c t).Observed L price ∧ (groupSeg c t).fields = fun _ => r.toE2 := by
  obtain ⟨_,mem,paid,eq,_⟩ := group_ok h
  exact ⟨⟨⟨mem,True.intro⟩,paid⟩,funext fun _ => eq⟩

theorem combine_eq {k : Fin 3} (hk : k ≠ 2) {xs : Array Packed674.Sample} {high : ByteArray}
    {init out : MixState} (h : Success L (forIn xs init (combine (tree k) high r)) c out t) :
    out = xs.toList.foldl (mixStep (Basis.bits k) r (highFour high)) init := by
  have eb : (if tree k == .first then 15 else 11) = Basis.bits k := by
    fin_cases k <;> first | rfl | contradiction
  rw [← Array.forIn_toList] at h
  generalize xs.toList = ys at h ⊢
  induction ys generalizing c init with
  | nil => rw [List.forIn_nil] at h; exact (pure_ok h).1
  | cons a ys ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step,u,hu,rest⟩ := success_bind h
    unfold combine at hu
    obtain ⟨rfl,rfl⟩ := pure_ok hu
    rw [List.foldl_cons]
    dsimp only at rest
    rw [eb] at rest
    exact ih rest

theorem group_clear {price : Nat} {p : Plan} {x : E2} {T : E2[X]} {ss : List Packed674.Sample}
    (h : Success L (group price) c r t) (clean : ¬FullBad L) (live : (book p L).failed = false)
    (assigned : (groupSeg c t).Assigned L p price (switchEvent x T ss)) :
    (fun _ => r.toE2) ∉ switchEvent x T ss := by
  obtain ⟨obs,eq⟩ := group_observed h
  rw [← eq]
  exact Segment.clear obs clean live assigned

end
end Packed674.BEEP

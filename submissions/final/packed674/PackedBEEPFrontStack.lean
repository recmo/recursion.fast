import PackedBEEPFrontBatch
import PackedBEEPFrontRead
import PackedBEEPFrontFinish

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
open Lvm.FS Machine.Future Wire Lvm.Bip Lvm6.UnifiedPot
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)

theorem initialBatch (t : FE2) (v : ByteArray) (r : FE2) :
    (initialTarget t (Array.ofFn fun i : Fin 3 => readE v (16*i.val)) r).toE2 =
      firstBatch t.toE2 v r.toE2 := by
  have vec : (Array.ofFn fun i : Fin 3 => readE v (16*i.val)) =
      #[readE v 0,readE v 16,readE v 32] := by
    apply Array.ext
    · simp
    intro i hi _
    rw [Array.size_ofFn] at hi
    interval_cases i <;> simp
  rw [vec]
  exact initial_correct _ _ _ _ _

namespace Execution
variable {L : Log} {c : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {e : Execution}

theorem Run.stack (run : e.Run L c target initial eq) {cl : FClaim} (val : cl.v = target)
    {p : Plan} (clean : ¬FullBad L) (live : (book p L).failed = false)
    (T : Tup E2 4)
    (assigned : (groupSeg e.u e.v).Assigned L p 4 (mixLoss T (frontWord cl) target.toE2 e.answers))
    (claim : frontWeight (frontWord cl) eq.lambda.toE2 T = (e.start target initial eq).2.1.toE2) :
    Ring.Claim.Holds 21 cl.dec (fun u => stackOf (stackPacked T) (bitsToNat u)) := by
  obtain ⟨obs,eqf⟩ := group_observed run.mix
  have avoid := Segment.clear obs clean live assigned
  apply stack_holds
  rw [val]
  by_contra ne
  rw [eqf,mixLoss,ite_eq_right ne] at avoid
  apply avoid
  refine mem_image.mpr ⟨eq.lambda.toE2,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  rw [← initialBatch]
  exact claim.symm

end Execution
end
end Packed674.BEEP

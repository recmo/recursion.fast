import UnifiedNodeOut
import UnifiedDispatch
import UnifiedResources

namespace Packed674.Unified.Emit
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm.Replay Lvm.QLink
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

private theorem initial : ∃ rest, blkLens spec.trBlks = 984 :: rest := by
  refine ⟨(blkLens spec.trBlks).tail, ?_⟩
  exact of_decide_eq_true (by decide +kernel)

private theorem header (m : Mem) (tB sB : Nat) :
    ∃ rest, bl (child m tB sB).π =
      wordsBytes (wsAt (rd m) (tB+11) 119) ++ rest := by
  have hp := plan4OutFacts_of_ok geometry.2.2.2
  have h1 : plan.getD 1 default = ⟨.fs 0 0,32+952⟩ := by decide +kernel
  let W := fun i => rd m (tB+i)
  obtain ⟨r,hr⟩ := bl_reassemble4_hdr (readTrace6 (blkLens spec.trBlks) W)
    plan hp.hP2 hp.hP0 ⟨952,h1⟩
  refine ⟨r, hr.trans ?_⟩
  obtain ⟨rest,eq⟩ := initial
  rw [eq]
  change (wordsBytes (wsAt W 7 123)).drop (8*4) ++ r = _
  rw [Lvm.X.wordsBytes_drop,wsAt_drop]
  have same : wsAt W (7+4) (123-4) = wsAt (rd m) (tB+11) 119 := by
    unfold wsAt
    apply List.map_congr_left
    intro i _
    simp [W,Nat.add_assoc]
  rw [same]

private theorem at_word (π : Proof) (m : Mem) (base k : Nat) (r : List UInt8)
    (bytes : bl π = wordsBytes (wsAt (rd m) base 119) ++ r) (hk : k+4 ≤ 119) :
    readDigestAt π (8*k) = digW (wsAt (rd m) (base+k) 4) := by
  have eq : ((bl π).drop (8*k)).take (8*4) =
      (digW (wsAt (rd m) (base+k) 4)).toList := by
    rw [bytes, List.drop_append_of_le_length (by
      simp [wordsBytes_length,wsAt]; omega), Lvm.X.wordsBytes_drop,wsAt_drop,
      List.take_append_of_le_length (by simp [wordsBytes_length,wsAt]; omega),
      Lvm.X.wordsBytes_take,wsAt_take _ _ _ _ (by omega),digW_toList (by simp [wsAt])]
  apply Vector.ext
  intro i hi
  have e := congrArg (fun l : List UInt8 => l.getD i 0) eq
  rw [getD_take' _ (by omega),Lvm6.X.getD_drop'] at e
  simpa [readDigestAt,Lvm.Replay.bl,Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD,hi] using e

/-- Both output digests come from the very header reconstructed from the
    trace. They cannot be supplied independently by the terminal prover. -/
theorem binding (m : Mem) (tB sB : Nat) (h : Header)
    (read : parse (child m tB sB).π = some h) :
    witness m tB sB = .node h.A h.B (child m tB sB) (child m tB sB) := by
  obtain ⟨r,hr⟩ := header m tB sB
  have a := at_word _ _ _ 1 r hr (by decide)
  have b := at_word _ _ _ 5 r hr (by decide)
  unfold parse at read
  split_ifs at read
  cases Option.some.inj read
  unfold witness
  simp only [Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] at a b
  rw [a,b]

/-- This bridge consumes the private ordered replay only. The hypotheses
    about the terminal stack must be supplied by the terminal circuit. -/
theorem witness_rel (S : Submission) (hv : S.V = Vwith dispatch)
    (m : Mem) (tB sB : Nat) (h : Header) (F : Digest)
    (statement : F = nodeStmt h.A h.B)
    (read : parse (child m tB sB).π = some h)
    (sz : (child m tB sB).π.size < 2^64)
    (n : (child m tB sB).tr.length ≤ S.qV)
    (cap : ∀ e ∈ (child m tB sB).tr, e.1.size ≤ queryCap)
    (sig : SigOk h.vk (traceDigest (child m tB sB).tr) (child m tB sB).σ = true)
    (run : (replay decision h).runSeq (child m tB sB).tr = some true) :
    RecursionFast.Rel (S.acc h.vk) F (witness m tB sB) := by
  rw [statement,binding m tB sB h read]
  exact (single_replay S hv h _ read).mpr ⟨sz,n,cap,sig,run⟩

end Packed674.Unified.Emit

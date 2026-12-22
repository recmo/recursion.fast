import PackedAdmit
import PackedRaggedLate
import PackedRetroLaw
import PackedJointExtractPlan

namespace Packed674.Binding
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
variable {L pre tail t : Log} {q : ByteArray} {a root : Digest} {k : Fin 3} {i : Nat}
    {req : Request} {v : Proof} {initial : Digest × Array Packed674.Sample} {c w : Wire.Cursor}
    {j : Fin L.length}


def extra : Extras := fun k pre _ => exceptions (tree k) pre

theorem prefix_cut (clean : ¬FullBad L) (dh : DrawHistory L v k req t)
    (seed : Seeded L k initial c w) (atSeed : At L v (seedIndex k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    {d : Digest} (draw : (req.query,d) ∈ L) :
    j.val+1 ≤ (drawPrefix L req).length := by
  obtain ⟨xs,ys,e⟩ := List.append_of_mem draw
  rw [← List.singleton_append,← List.append_assoc] at e
  rw [drawPrefix_eq clean e]
  have hist := dh.hist.prefix clean e
  rw [List.append_assoc] at e
  obtain ⟨_,eq⟩ := frozen_draw clean dh seed atSeed entry e hist
  have h := congrArg List.length eq
  rw [frozenPrefix,List.length_take,List.length_take] at h
  omega

theorem bind_tree (clean : ¬FullBad L) (safe : ¬Packed674.Late.Bad L)
    (cap : L.length ≤ logCap) (dh : DrawHistory L v k req t)
    (seed : Seeded L k initial c w) (atSeed : At L v (seedIndex k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    (top : ¬ragBadTop28 L) (low : ¬ragBadMchg L) (no : ¬retro L) :
    Packet.Bound L k initial.1 req (L.take (j.val+1)) extra := by
  have sub : List.IsPrefix (drawPrefix L req) L := List.takeWhile_prefix _
  constructor
  · apply exceptions_card
    · obtain ⟨ys,he⟩ := sub
      exact ragNot_badTop28_of_append (he.symm ▸ top)
    · obtain ⟨ys,he⟩ := sub
      exact fun h => low (he ▸ ragBadMchg_mono h)
  · intro last ps _ run _ p _ miss row op
    obtain ⟨d,draw,pay⟩ := paid_draw run
    have le := prefix_cut clean dh seed atSeed entry draw
    have hp : p.val < (tree k).count := op.1
    refine ⟨op.freeze entry.early ?_,unique_cut le sub clean hp miss initial.1⟩
    intro s i eq pos late
    obtain ⟨q,a,node,mem,absent,short,key⟩ := late_request le sub clean top hp miss eq pos late
    have hi : i < 2*(tree k).count := by
      rw [← eq]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) ((tree k).leaf_range p.val hp).2
    exact no (admit_late clean safe cap dh seed atSeed entry draw pay pos hi node mem absent short key)

end
end Packed674.Binding

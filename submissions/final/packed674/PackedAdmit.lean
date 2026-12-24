import PackedRetro
import PackedChronology
import PackedLateAdmission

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


theorem charged (pos : 0 < i) (hi : i < 2*(tree k).count)
    (node : (tree k).NodeRequest i q) (short : (tree k).width i < 31)
    (mem : trimMchg ((tree k).width i) a ∈
      Packed674.Late.pool k (canonical (tree k)) L i) : a ∈ charge L q := by
  have add : 2^i.log2 + offset i = i :=
    Nat.add_sub_of_le ((Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl).1
  have idx : (tree k).idx = k.val := by fin_cases k <;> rfl
  have band := Packed674.Late.band_mem pos hi short
  unfold charge
  rw [classify_request pos hi node,node_width,idx]
  simp only [dite_eq_left (show k.val < 3 ∧ (tree k).width i < 31 from ⟨k.isLt,short⟩),
    Fin.eta,add,ite_eq_left band,mem_satisfying]
  exact mem

theorem frozen_draw (clean : ¬FullBad L) (dh : DrawHistory L v k req t)
    (seed : Seeded L k initial c w) (atSeed : At L v (seedIndex k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    (eq : L = pre ++ tail) (hist : History pre req.query t) :
    rootAt (drawPast k t) k = initial.1 ∧ frozenPrefix pre initial.1 = L.take (j.val+1) := by
  obtain ⟨s,tr⟩ := dh.past
  obtain ⟨z,hz⟩ := dh.prev pre hist
  have hr := tr.rootAt clean (draw_late k).1 seed atSeed eq hz
  have hf := tr.frozen clean (draw_late k).1 seed atSeed eq hz entry
  rw [hr] at hf
  exact ⟨hr,hf⟩

theorem admit_late (clean : ¬FullBad L) (safe : ¬Packed674.Late.Bad L)
    (cap : L.length ≤ logCap) (dh : DrawHistory L v k req t)
    (seed : Seeded L k initial c w) (atSeed : At L v (seedIndex k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    {d : Digest} (draw : (req.query,d) ∈ L) (pay : Wire.ticket d < (tree k).threshold)
    (pos : 0 < i) (hi : i < 2*(tree k).count)
    (node : (tree k).NodeRequest i q) (mem : (q,a) ∈ L) (absent : (q,a) ∉ drawPrefix L req)
    (short : (tree k).width i < 31)
    (key : canonical (tree k) (L.take (j.val+1)) initial.1 i =
      some (trimMchg ((tree k).width i) a)) : retro L := by
  obtain ⟨pre,tail,eq,early,hist⟩ := later clean dh.hist draw mem (request_ne _ _ node) absent
  refine retro_of_charge eq (List.ne_nil_of_mem early) (charged pos hi node short ?_)
  rw [List.append_assoc] at eq
  have ok : ¬FullBad pre := not_fullBad_of_append (eq ▸ clean)
  have ss : ¬Packed674.Late.Bad pre := fun bad => safe (eq.symm ▸ Packed674.Late.bad_mono bad)
  have size : pre.length ≤ logCap := by rw [eq,List.length_append] at cap; omega
  obtain ⟨hr,hf⟩ := frozen_draw clean dh seed atSeed entry eq hist
  apply Packed674.Late.mem_pool ok ss size hist early pay
  dsimp only
  rwa [hr,hf]

end
end Packed674.Binding

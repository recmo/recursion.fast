import PackedBEEPRootTrail

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section

variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Wire.Cursor}
    {j : Fin L.length} {root : Digest} {l : Layer}

theorem frozen_sub (e : RootEntry l L root j) (eq : L = pre ++ tail)
    (early : j.val < pre.length) : frozenPrefix pre root = L.take (j.val+1) := by
  have sub : pre = L.take pre.length := by rw [eq,List.take_left]
  have mem : root ∈ pre.map Prod.snd := by
    obtain ⟨x,y,h⟩ := e.query
    rw [sub]
    exact List.mem_map.mpr ⟨_,List.mem_iff_getElem.mpr ⟨j.val,by simp; omega,
      by rw [List.getElem_take,h]⟩,rfl⟩
  let i := (pre.map Prod.snd).idxOf root
  have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
  have val : pre[i].2 = root := by
    simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  have get : pre[i] = L[i]'(by rw [eq]; simp; omega) := by
    have h : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← h]
    rw [List.getElem_take]
  rw [get] at val
  have same := congrArg Fin.val (e.unique ⟨i,by rw [eq]; simp; omega⟩ val)
  change pre.take (i+1) = _
  change i = j.val at same
  rw [same,sub,List.take_take,min_eq_left early]

theorem capped_entry (hist : History pre q t) {x : ByteArray} {d : Digest} (h : (x,d) ∈ t) :
    x.size ≤ queryCap := by
  induction hist with
  | start =>
    have e := (Prod.mk.inj (List.mem_singleton.mp h)).1
    rw [e]; decide
  | next past _ _ ih =>
    rcases List.mem_cons.mp h with e|e
    · rw [(Prod.mk.inj e).1]; exact past.capped
    · exact ih e

theorem Trail.frozen (h : Trail L v t m s) (clean : ¬FullBad L) (hi : seedIndex k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (seedIndex k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : RootEntry (tree k) L initial.1 j) :
    frozenPrefix pre (Chain.rootAt t k) = L.take (j.val+1) := by
  rw [h.rootAt clean hi seed a eq hist]
  refine frozen_sub entry eq ?_
  obtain ⟨d,mem⟩ := queryAt_mem (t := t) (p := seedIndex k) (by rw [h.len]; omega)
  rw [h.seed_query clean hi seed a eq hist] at mem
  obtain ⟨i,lt,get⟩ := List.mem_iff_getElem.mp (hist.sub _ mem)
  have size := (Wire.seed_logged seed.source.1).1
  obtain ⟨x,y,hxy⟩ := entry.query
  have large : i < L.length := by rw [eq,List.length_append]; omega
  have get' : L[i].1 = Wire.seedQuery c := by simp only [eq,List.getElem_append_left lt,get]
  have present : ((tree k).pair 1 x y,Wire.seedRoot c) ∈ L := by
    rw [← Wire.seed_root seed.source.1]
    exact List.mem_iff_getElem.mpr ⟨j.val,j.isLt,hxy⟩
  have early := Wire.seed_before c size (capped_entry hist mem) clean ⟨i,large⟩ get' present
  rw [← Wire.seed_root seed.source.1] at early
  obtain ⟨z,hz,hget⟩ := List.mem_iff_getElem.mp early
  rw [List.length_take] at hz
  change z < min i L.length at hz
  rw [List.getElem_take] at hget
  have same := congrArg Fin.val (entry.unique ⟨z,by omega⟩ (congrArg Prod.snd hget))
  change z = j.val at same
  omega

theorem Trail.dataAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : seedIndex k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (seedIndex k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : RootEntry (tree k) L initial.1 j)
    {r : Nat} (cut : r = j.val+1) :
    Chain.dataAt pre t k = rowsBefore L k r initial.1 := by
  funext i
  unfold Chain.dataAt seedData rowsBefore
  rw [h.frozen clean hi seed a eq hist entry,h.rootAt clean hi seed a eq hist,cut]

end
end Packed674.Machine.Chain

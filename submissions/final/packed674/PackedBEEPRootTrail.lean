import PackedBEEPSeedAuth
import PackedHistoryBack

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section

variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Wire.Cursor}

def queryAt (t : Log) (p : Nat) := (t.reverse[p]?.getD default).1

def rootAt (t : Log) (k : Fin 3) : Digest :=
  let q := queryAt t (seedIndex k)
  win q (q.size-40)

def dataAt (pre t : Log) (k : Fin 3) := seedData k pre (rootAt t k)

theorem queryAt_mem (hi : p < t.length) : ∃ d, (queryAt t p,d) ∈ t := by
  have h : p < t.reverse.length := by simpa
  let d := t.reverse[p]
  have hd : t.reverse[p]? = some d := List.getElem?_eq_getElem h
  exact ⟨d.2,by rw [queryAt,hd,Option.getD_some]; exact List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨_,hd⟩)⟩

theorem Trail.seed_query (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (p+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    queryAt t p = Wire.seedQuery c := by
  obtain ⟨run,anchor⟩ := seed.source
  obtain ⟨seg,_,query,_,fin,_⟩ := seed_capture run anchor
  obtain ⟨z,d,hz,hd⟩ := h.data p (by omega)
  have he : d = seg.draw 0 := Option.some.inj (hd.symm.trans (at_draw clean fin a 0).answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨p,hz⟩))
  have sub : (target v p z,d) ∈ L := by rw [eq]; exact List.mem_append_left _ mem
  rw [Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  rw [queryAt,hz,Option.getD_some]
  exact (congrArg Prod.fst (List.inj_on_of_nodup_map nd sub fin.1 he)).trans query

theorem Trail.rootAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : seedIndex k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (seedIndex k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    Chain.rootAt t k = initial.1 := by
  have size := (Wire.seed_logged seed.source.1).1
  simp only [Chain.rootAt,h.seed_query clean hi seed a eq hist,Wire.seed_suffix c size,
    Wire.seed_root seed.source.1]

end
end Packed674.Machine.Chain

import PackedLatePool

namespace Packed674.Late
open RecursionFast Lvm.FS Finset Machine Machine.Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {k : Fin 3} {L t : Log} {i : Nat} {target : Target} {value : Digest}

theorem mem_pool (clean : ¬FullBad L) (safe : ¬Bad L) (cap : L.length ≤ logCap)
    {g : ByteArray} {d : Digest} (hist : History L g t)
    (mem : (g,d) ∈ L) (pay : Wire.ticket d < (tree k).threshold)
    (canonical : let root := rootAt (drawPast k t) k
                 target (frozenPrefix L root) root i = some value) :
    value ∈ pool k target L i := by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp mem
  have hc : j ∈ charges (tree k) L := ordinary_mem cap hj (by rw [e]; exact pay)
  rw [pool,ite_eq_right safe]
  refine mem_biUnion.mpr ⟨j,hc,?_⟩
  have he : obligation k target L i j = some value := by
    rw [obligation,dite_eq_left hj]
    simp only [e,hist.canonical clean]
    exact canonical
  simp [he]

end
end Packed674.Late

import PackedBEEPCandidate

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open Machine Wire Machine.Future
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

variable {k : Fin 3} (x : Position k → Word) (data : Position k → ByteArray)

def JointAssigned (L : Log) (p : Plan) (s : LayerState x 4) (b : Block) : Prop :=
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  b.seed.Assigned L p (Wire.seedPrice (tree k)) (jointWindow x data s.word (floor k 0)) ∧
  b.first.segment.Assigned L p (Wire.priceAt (tree k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (Wire.priceAt (tree k) 1) (event₁ x t b.second.data) ∧
  b.third.segment.Assigned L p (Wire.priceAt (tree k) 2) (event₂ x u b.third.data) ∧
  b.last.segment.Assigned L p (Wire.priceAt (tree k) 3) (event₃ x v b.last.data)

theorem JointAssigned.assigned {L : Log} {p : Plan} {s : LayerState x 4} {b : Block}
    (h : JointAssigned x data L p s b) : Assigned x L p s b :=
  ⟨⟨_,fun _ m => mem_union_left _ m,h.1⟩,h.2⟩

-- No weight or later challenge is needed to pick a candidate. The seed has
-- already been answered when the next position request is submitted.
def select (cs : List Packed674.Sample) : Tup E2 4 :=
  if h : ∃ T ∈ candidates x data, passes cs T then h.choose else 0

theorem select_eq {L : Log} {b : Block} {s : Wire.State} {W : Weight} {P : E2[X]} {r : Request}
    (h : Settled L k s b W P r) {T : Tup E2 4} (deg : DegLE (Recovery.degree k) T)
    (cand : Candidate k x data W s.2.1.toE2 b.first.data.cs T)
    {p : Plan} (clean : ¬FullBad L) (live : (book p L).failed = false)
    (Q : Wd E2 (univ.image x).card 4)
    (assigned : b.seed.Assigned L p (Wire.seedPrice (tree k)) (jointWindow x data Q (floor k 0))) :
    select x data b.first.data.cs = T := by
  obtain ⟨_,checks,R,hR,large⟩ := cand
  have mem : T ∈ candidates x data := mem_biUnion.mpr ⟨R,hR,(mem_tupleList _ _ _ _ _).mpr
    ⟨deg,(Nat.le_add_right _ _).trans large⟩⟩
  have ex : ∃ U ∈ candidates x data, passes b.first.data.cs U := ⟨T,mem,checks⟩
  have bound := Segment.clear h.observed.1 clean live assigned
  have safe : fullProbes b.seed.fields ∉ conflicts x data :=
    fun m => bound (mem_union_right _ ((window_mem _ _ _).mpr m))
  rw [select,dite_eq_left ex]
  apply distinguish x data safe ex.choose_spec.1 mem
  intro i
  obtain ⟨check,read,eq⟩ := h.probes i
  rw [eq]
  exact (ex.choose_spec.2 check read).trans (checks check read).symm

end
end Packed674.BEEP

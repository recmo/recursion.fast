import PackedBEEPSelection

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters Recovery
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

def pureData (k : Fin 3) (pre : Log) (root : Digest) (j : Position k) :=
  ((tree k).prefixRow pre root j.val).getD .empty

variable {L : Log} {k : Fin 3} {b : BEEP.Block} {pre : Log} {root : Digest}
    {x : Position k → Word} {P : E2[X]} {req : BEEP.Request}

theorem sites_pure (j : Position k) (h : j ∈ sites k pre root x b.challenges P) :
    RowFold.result (x j) b.challenges (pureData k pre root j) = P.eval (embed (x j)) := by
  obtain ⟨row,hit,eq⟩ := (mem_filter.mp h).2
  rw [pureData,hit,Option.getD_some,eq]

theorem pure_quota {p : Future.Plan} (clean : ¬FullBad L) (live : (Future.book p L).failed = false)
    (extra : Finset Nat) (small : extra.card ≤ Future.slack (tree k))
    {ps : List Nat} {last : Digest}
    (hd : ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last)))
    (assigned : ∀ log a tail, L = (log ++ [(req.query,a)]) ++ tail →
      log ≠ [] ∧ p.issue log req.query = Future.test (tree k)
        ((sites k pre root x b.challenges P).image Fin.val ∪ extra))
    (sampled : ∀ j : Position k, j.val ∈ ps → ∃ row,
      (tree k).Opened root L j.val row ∧ RowFold.result (x j) b.challenges row = P.eval (embed (x j)))
    (bound : ∀ i ∈ ps, i < domainSize k)
    (early : ∀ j : Position k, j.val ∈ ps → j.val ∉ extra → ∀ row,
      (tree k).Opened root L j.val row → (tree k).prefixRow pre root j.val = some row) :
    agreement k + 21 ≤ (sites k pre root x b.challenges P).card := by
  let S := sites k pre root x b.challenges P
  have pos : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ extra := by
    intro j hj
    by_cases ex : j ∈ extra
    · exact mem_union_right _ ex
    let i : Position k := ⟨j,bound j hj⟩
    obtain ⟨row,op,eq⟩ := sampled i hj
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_univ _,row,early i hj ex row op,eq⟩,rfl⟩)
  have mem : ∃ a, (req.query,a) ∈ L := by
    unfold Layer.draw at hd
    split at hd
    · obtain ⟨a,ma,_⟩ := Layer.query_inv hd
      exact ⟨a,ma⟩
    · cases hd
  obtain ⟨a,ma⟩ := mem
  obtain ⟨log,tail,eq⟩ := List.append_of_mem ma
  rw [show (req.query,a)::tail = [(req.query,a)] ++ tail from rfl,← List.append_assoc] at eq
  obtain ⟨ne,issue⟩ := assigned log a tail eq
  rw [eq] at clean live hd
  have miss : (S \ ((List.finRange _).filter (fun _ => true)).toFinset).card ≤ Future.slack (tree k) := by
    rw [sdiff_eq_empty_iff_subset.mpr (by intro j _; simp)]
    simp
  exact (Future.draw_quota S extra small _ miss ne clean live hd issue pos).1

end
end Packed674.Machine

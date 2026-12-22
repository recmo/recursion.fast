import PackedDrawn
import PackedJointPlan

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

-- No suffix of the log, machine state or proof is an input to this set.
def sites (k : Fin 3) (pre : Log) (root : Digest) (x : Position k → Word)
    (cs : Array (FE2 × FE2)) (P : E2[X]) : Finset (Position k) :=
  univ.filter fun j => ∃ row, (tree k).prefixRow pre root j.val = some row ∧
    RowFold.result (x j) cs row = P.eval (embed (x j))

variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L}
  {root : Digest} {x : Position k → Word} {cs : Array (FE2 × FE2)} {P : E2[X]}

theorem sites_hit {j : Position k}
    (mem : j ∈ sites k (L.take r.cutoff) root x cs P) :
    readable k r root j ∧ RowFold.result (x j) cs (rawRow k r root j) = P.eval (embed (x j)) := by
  obtain ⟨row,hit,eq⟩ := (mem_filter.mp mem).2
  simp [readable,rawRow,hit,eq]

theorem sites_hidden (M : Mem) :
    let S := sites k (L.take r.cutoff) root x cs P
    S \ S.filter (fun j => present k r root M j = true) =
      S.filter (fun j => DomainLog.point M k.val j.val = none) := by
  dsimp only
  ext j
  by_cases m : j ∈ sites k (L.take r.cutoff) root x cs P
  · simp [present,m,(sites_hit (r := r) m).1]
  · simp [m]

theorem sites_opened (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Position k) {row : ByteArray} (op : (tree k).Opened root (L.take r.cutoff) j.val row)
    (clear : (tree k).Clear r root j.val)
    (eq : RowFold.result (x j) cs row = P.eval (embed (x j))) :
    j ∈ sites k (L.take r.cutoff) root x cs P :=
  mem_filter.mpr ⟨mem_univ _,row,raw_eq s hs st j (reads_of_opened _ r _ _ _ op clear),eq⟩

end
end Packed674.Machine

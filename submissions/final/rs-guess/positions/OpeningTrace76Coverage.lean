import OpeningTrace76Sampled
import OpeningTrace76Prefix
import OpeningTrace76Quota

namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine Packed674.Layer Packed674.Wire
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

def data (l : Layer) (pre : Log) (root : Digest) (j : Fin (sites l)) :=
  (prefixRow l pre root j.val).getD ByteArray.empty

def matchedSites (l : Layer) (pre : Log) (root : Digest) (x : Fin (sites l) → Word)
    (cs : Pairs) (P : E2[X]) : Finset (Fin (sites l)) :=
  univ.filter fun j => ∃ row, prefixRow l pre root j.val = some row ∧
    RowFold.result (x j) cs row = P.eval (embed (x j))

variable {l : Layer} {pre L : Log} {root : Digest} {cs : Pairs} {poly : Array FE2}
    {x : Fin (sites l) → Word} {P : E2[X]} {c t : Cursor} {out : Nat × Array Packed674.Sample}

theorem matches_hit (j : Fin (sites l)) (h : j ∈ matchedSites l pre root x cs P) :
    RowFold.result (x j) cs (data l pre root j) = P.eval (embed (x j)) := by
  obtain ⟨row,r,eq⟩ := (mem_filter.mp h).2
  simpa only [data,r,Option.getD_some] using eq

def Frozen (l : Layer) (root : Digest) (L : Log) (cutoff : Nat) (extra : Finset Nat) : Prop :=
  (∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff) ∧
  ∀ p : Fin (sites l), p.val ∉ extra →
    (∀ s j, leaf l p.val / 2^s = j → 0 < j → ¬ LateEdge l root L cutoff j) ∧
    Unambiguous l (L.take cutoff) root p.val

def request (c : Cursor) := digestBytes c.st ++ c.pi.extract c.k (c.k+8)

theorem coverage {cutoff H : Nat} {extra : Finset Nat} {a : Digest} {tail : Log}
    (auth : Openings L l root cs poly c out t)
    (consistent : ∀ j : Fin (sites l), ∀ z, (l.point j.val).runLog L = some z → z = (x j).toNat)
    (early : l ≠ .last → ∀ s ∈ out.2.toList, s.target.toE2 = P.eval s.z.toE2)
    (finalEq : l = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64))
    (clean : ¬FullBad L) (bound : Frozen l root L cutoff extra)
    (small : extra.card ≤ H) (log : L = (pre ++ [(request c,a)]) ++ tail)
    {p : Future.Plan} (ne : pre ≠ [])
    (issued : p.issue pre (request c) =
      (Draw.priced l H ((matchedSites l (L.take cutoff) root x cs P).image Fin.val ∪ extra)).run)
    (live : (Future.book p L).failed = false) :
    Draw.agreement l + 21 ≤ (matchedSites l (L.take cutoff) root x cs P).card := by
  obtain ⟨ps,u,draw,_,ev,_⟩ := auth
  have found := sampled x P consistent ev early finalEq
  have covered : ∀ i ∈ ps, i ∈ (matchedSites l (L.take cutoff) root x cs P).image Fin.val ∪ extra := by
    intro i hi
    by_cases ex : i ∈ extra
    · exact mem_union_right _ ex
    let j : Fin (sites l) := ⟨i,ev.bound i hi⟩
    obtain ⟨row,op,eq⟩ := found j hi
    obtain ⟨stable,clear⟩ := bound.2 j ex
    exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr
      ⟨mem_univ _,row,clear.row (op.freeze bound.1 stable),eq⟩,rfl⟩)
  rw [log] at clean draw live
  exact Draw.quota small clean draw covered ne issued live

end
end Trial.Entry.Opening.Trace.Auth

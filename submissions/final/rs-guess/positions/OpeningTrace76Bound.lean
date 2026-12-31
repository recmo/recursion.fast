import OpeningTrace76Coverage
import OpeningTrace76Authenticated

namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine Packed674.Layer Packed674.Wire
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {l : Layer} {L : Log} {root : Digest} {cs : Pairs} {poly : Array FE2}
    {x : Fin (sites l) → Word} {P : E2[X]} {c t : Cursor} {out : Nat × Array Packed674.Sample}

theorem Openings.paid (auth : Openings L l root cs poly c out t) :
    ∃ a pre tail, L = (pre ++ [(request c,a)]) ++ tail ∧ Wire.ticket a < Opening.ticket l := by
  obtain ⟨_,_,draw,_⟩ := auth
  unfold trialDraw at draw
  split at draw
  · obtain ⟨a,mem,h⟩ := Layer.query_inv draw
    dsimp only at h
    split at h
    · rename_i paid
      obtain ⟨pre,tail,eq⟩ := List.append_of_mem mem
      rw [← List.singleton_append,← List.append_assoc] at eq
      exact ⟨a,pre,tail,eq,paid⟩
    · cases h
  · cases draw

structure Bound (l : Layer) (L : Log) (root : Digest) (cs : Pairs)
    (x : Fin (sites l) → Word) (P : E2[X]) (cutoff : Nat) (c : Cursor) : Prop where
  clean : ¬FullBad L
  consistent : ∀ j : Fin (sites l), ∀ z, (l.point j.val).runLog L = some z → z = (x j).toNat
  posted : ∀ a pre tail, L = (pre ++ [(request c,a)]) ++ tail → Wire.ticket a < Opening.ticket l →
    ∃ H extra, ∃ p : Future.Plan, Frozen l root L cutoff extra ∧ extra.card ≤ H ∧ pre ≠ [] ∧
      p.issue pre (request c) =
        (Draw.priced l H ((matchedSites l (L.take cutoff) root x cs P).image Fin.val ∪ extra)).run ∧
      (Future.book p L).failed = false

theorem Bound.enough {cutoff : Nat} (h : Bound l L root cs x P cutoff c)
    (auth : Openings L l root cs poly c out t)
    (early : l ≠ .last → ∀ s ∈ out.2.toList, s.target.toE2 = P.eval s.z.toE2)
    (finalEq : l = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64)) :
    Draw.agreement l + 21 ≤ (matchedSites l (L.take cutoff) root x cs P).card := by
  obtain ⟨a,pre,tail,log,paid⟩ := auth.paid
  obtain ⟨_,_,_,frozen,small,ne,issued,live⟩ := h.posted a pre tail log paid
  exact coverage auth h.consistent early finalEq h.clean frozen small log ne issued live

end
end Trial.Entry.Opening.Trace.Auth

import OpeningTrace76Recover
import OpeningTrace76Bound

-- From actual sampled rows to the common polynomial selected on the
-- prefix. Assignment and exclusion of binding events remain explicit.
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset Polynomial
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open Domain Trial.Entry.Opening.Trace.Auth
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {root : Digest} {L : Log} {a : Pairs} {P : E2[X]} {cur : PartialOpening}
    {cutoff : Nat} {c t : Cursor} {out : Nat × Array Packed674.Sample}

theorem First.from_openings (x : Fin (Opening.sites .first) → Word) (W : BEEP.Weight)
    (claim : E2) (b : First) (obs : b.logged L cur a)
    (auth : Openings L .first root a #[] c out t)
    (binding : Bound .first L root a x P cutoff c)
    (early : ∀ s ∈ out.2.toList, s.target.toE2 = P.eval s.z.toE2)
    (hr : ¬ Repeats 16 x) (hd : P.natDegree ≤ 24837)
    (holds : passes b.last.out (m := 0) (fun _ => P))
    (target : First.projected b W P = b.claim claim)
    (plan : Finset (Fin (Opening.sites .first)) → Plan)
    (live : ∀ R ∈ Charts.choices x, (book (plan R) L).failed = false)
    (run : ∀ R ∈ Charts.choices x,
      First.issued x (Auth.data .first (L.take cutoff) root) W claim L (plan R) b R) :
    let raw := Auth.data .first (L.take cutoff) root
    let T := select x raw 24837 69000 b.first.data.cs
    DegLE 24837 T ∧ Candidate x raw 69000 W claim b.first.data.cs T ∧
      Matches x raw (Auth.matchedSites .first (L.take cutoff) root x a P) T ∧
      69000 + 21 ≤ (Auth.matchedSites .first (L.take cutoff) root x a P).card := by
  have large := binding.enough auth (fun _ => early) (by intro h; cases h)
  have h := First.recover x _ W claim b obs binding.clean hr large hd
    (by rw [obs.2.2.1]; exact matches_hit) holds target plan live run
  exact ⟨h.1,h.2.1,h.2.2,large⟩

theorem Later.from_openings (l : Later.Stage) (x : Fin (Opening.sites (Later.layer l)) → Word)
    (W : BEEP.Weight) (claim : E2) (b : Block) (obs : logged b L (Later.layer l) cur a)
    {poly : Array FE2} (auth : Openings L (Later.layer l) root a poly c out t)
    (binding : Bound (Later.layer l) L root a x P cutoff c)
    (early : Later.layer l ≠ .last → ∀ s ∈ out.2.toList, s.target.toE2 = P.eval s.z.toE2)
    (finalEq : Later.layer l = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64))
    (hr : ¬ Repeats 16 x) (hd : P.natDegree ≤ Later.degree l)
    (holds : passes b.last.out (m := 0) (fun _ => P))
    (target : BEEP.projected b W P = b.claim claim)
    (plan : Finset (Fin (Opening.sites (Later.layer l))) → Plan)
    (live : ∀ R ∈ Charts.choices x, (book (plan R) L).failed = false)
    (run : ∀ R ∈ Charts.choices x,
      Later.issued x (Auth.data (Later.layer l) (L.take cutoff) root) W claim l L (plan R) b R) :
    let raw := Auth.data (Later.layer l) (L.take cutoff) root
    let T := select x raw (Later.degree l) (Domain.marks l) b.first.data.cs
    DegLE (Later.degree l) T ∧ Candidate x raw (Domain.marks l) W claim b.first.data.cs T ∧
      Matches x raw (Auth.matchedSites (Later.layer l) (L.take cutoff) root x a P) T ∧
      Domain.marks l + 21 ≤ (Auth.matchedSites (Later.layer l) (L.take cutoff) root x a P).card := by
  have large := binding.enough auth early finalEq
  rw [show Draw.agreement (Later.layer l) = Domain.marks l by cases l <;> rfl] at large
  have h := Later.recover x _ W claim l b obs binding.clean hr large hd
    (by rw [obs.2.2.1]; exact matches_hit) holds target plan live run
  exact ⟨h.1,h.2.1,h.2.2,large⟩

end
end Trial.Entry.Opening.Trace

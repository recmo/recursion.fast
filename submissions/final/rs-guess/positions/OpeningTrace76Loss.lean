import OpeningTrace76SeedAssigned

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule

open Machine.Charts (domain)

variable {n : Nat} (x : Fin n → Word) (raw : Fin n → ByteArray) (R : Finset (Fin n))
    (W : Weight) (claim : E2) (cs : List Sample)
attribute [local irreducible] Domain.candidates Machine.Charts.rows

theorem first_loss :
    First.joint (domain x) (69000+2) (Domain.initial x raw 69000 W claim cs R)
      (Domain.candidates x 24837 69000 raw) =
    First.joint (domain x) (69000+2) (Domain.initial x raw 69000 0 0 [] R)
      (Domain.candidates x 24837 69000 raw) := by simp only [First.joint,First.seedLoss,Domain.initial]

theorem later_loss (l : Later.Stage) :
    Later.joint (domain x) (Domain.marks l+2) (Domain.initial x raw (Domain.marks l) W claim cs R)
      (Domain.candidates x (Later.degree l) (Domain.marks l) raw) l =
    Later.joint (domain x) (Domain.marks l+2) (Domain.initial x raw (Domain.marks l) 0 0 [] R)
      (Domain.candidates x (Later.degree l) (Domain.marks l) raw) l := by simp only [Later.joint,Later.seedLoss,Domain.initial]

end
end Trial.Entry.Opening.Trace.Route

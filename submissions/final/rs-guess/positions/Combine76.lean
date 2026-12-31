import Switch76
import OpeningTrace76Live
import FrontBatch76

namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset Polynomial
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open Domain Trial.Entry.Opening.Trace.Auth Trial.Entry.Opening.Trace.Route
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192


structure Sequence.Issued (u : Sequence) (L : Log) (X : Coordinates)
    (s : Initial.Data) (target : FE2) (v : Pending) (i j k : Fin L.length) (W : Weight) : Prop where
  first : ChartsLive L X .first (fun p R => First.issued (X .first)
    (Auth.data .first (L.take (i.val+1)) s.cap) W (u.beginAt s target v).target.toE2 L p u.first R)
  mid : ChartsLive L X .middle (fun p R => Later.issued (X .middle)
    (Auth.data .middle (L.take (j.val+1)) u.j.next.1)
    (midWeight W u.first u.d) u.j.target.toE2 .middle L p u.mid R)
  last : ChartsLive L X .last (fun p R => Later.issued (X .last)
    (Auth.data .last (L.take (k.val+1)) u.k.next.1)
    (lastWeight W u.first u.mid u.d u.e) u.k.target.toE2 .last L p u.last R)
  firstMix : u.d.clear (u.first.projected W)
    (earlyPoly X .first (L.take (j.val+1)) u.j.next u.d.high)
  midMix : u.e.clear (BEEP.projected u.mid (midWeight W u.first u.d))
    (earlyPoly X .middle (L.take (k.val+1)) u.k.next u.e.high)

variable {L : Log} {s : Initial.Data} {target : FE2} {v : Pending}
  {a b : Pairs} {u : Sequence} {i j k : Fin L.length} {c : Cursor}
  {e : Opening76Domain.Events} {z : Table.Assignment Opening76Domain.keys}

open Opening76Domain (points Live)

theorem Sequence.Observed.recover (h : u.Observed L s target v a b)
    (live : Live e L z)
    (r₀ : RootEntry .first L s.cap i) (r₁ : RootEntry .middle L u.j.next.1 j)
    (r₂ : RootEntry .last L u.k.next.1 k)
    {out : Nat × Array Packed674.Sample} {stop : Cursor} {t : Log}
    (auth : Openings L .last u.k.next.1 v.cs (tailPoly v.high) c out stop)
    (draw : DrawAt L .last u.k.next.1 v.cs c t) (poly : terminalAt t = tailPoly v.high)
    (checks : ∀ x ∈ v.samples, terminalCheck x (tailPoly v.high) = true)
    (r : Capture.Result)
    (eq : frontWeight (Bridge.placed (Public.allTerms r)) v.eq.lambda.toE2
      (view a b v) = v.eq.required.toE2)
    (events : u.Issued L (points z) s target v i j k
      (frontWeight (Bridge.placed (Public.allTerms r)) v.eq.lambda.toE2)) :
    let T := Route.message (points z) .first (L.take (i.val+1)) s.cap s.samples
    firstBatch target.toE2 u.answers v.eq.lambda.toE2 =
      frontWeight (Bridge.placed (Public.allTerms r)) v.eq.lambda.toE2 T ∧
    Returned L (points z) .first (i.val+1) (u.beginAt s target v)
      (frontWeight (Bridge.placed (Public.allTerms r)) v.eq.lambda.toE2) a
      (earlyPoly (points z) .first (L.take (j.val+1)) u.j.next u.d.high) := by
  have few := (Opening76Domain.clean_points live.good).2.2.2
  have bound := draw.terminal live.safe r₂.atRoot poly
  have tail := h.terminal eq checks auth bound (few .last) events.last
  have mid := h.middle live.safe r₁ r₂ tail events.midMix (few .middle) events.mid
  have fst := h.initial live.safe r₀ r₁ (front_tail _ _) mid events.firstMix (few .first) events.first
  exact ⟨FirstBatch.batch_eq (initial := (s.cap,s.samples)) (v := u.answers)
    (target := target) (lambda := v.eq.lambda) (r := r) fst.2.1,fst⟩

end
end Trial.Entry.Opening.Trace

import UnifiedFrob

namespace Packed674.Unified.Terminal.Batch
open Lvm6 Placement
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V
open Lvm6.Ring Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

def scalar (pub : Nat → K) (o : Evaluation) (v : E2) :=
  typedClaim o.ry (v - atPoint (2^21) o.ry (known pub) - o.wEval)

theorem scalar_ma (pub : Nat → K) (o : Evaluation) (v : E2) :
    (scalar pub o v).Multiaffine 21 := by
  unfold scalar
  exact typed_multiaffine o.ry _

theorem recover (sp : KClaim E2 × KClaim E2) (o : Evaluation) (pub : Nat → K)
    (v : E2) (q : Stack)
    (bot : actual false sp.1 q = target false sp.1)
    (top : actual true sp.2 q = target true sp.2)
    (planes : atPoint (2^21) o.ry (Placement.bits q) = o.wEval)
    (ty : (scalar pub o v).Holds 21 q) :
    KBB.SpongeClaimsB 12 25 (Placement.column q) (Placement.output q) sp ∧ atPoint (2^21) o.ry (Placement.view q pub) = v := by
  unfold actual target at bot top
  refine ⟨⟨(sub_left_inj.mp bot).symm, (sub_left_inj.mp top).symm⟩, ?_⟩
  apply (typed_iff q pub o.ry v).mp
  rw [planes]
  exact ty

open Classical in
def batchSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (sp : KClaim E2 × KClaim E2) (hs : KBB.SpongeShapeB 12 sp) (o : Evaluation)
    (pub : Nat → K) (v : E2) (stk : β → Stack) (R : β → Prop)
    (low : ∀ q, R q → ∀ i < 2^21, stk q i ∈ Subfield32.low) :
    Spec (frobEndB sp o)
      (Doomed C fun q => (KBB.SpongeClaimsB 12 25 (Placement.column (stk q)) (Placement.output (stk q)) sp ∧
        atPoint (2^21) o.ry (Placement.view (stk q) pub) = v) ∧ R q)
      (fun fb h => Doomed C (fun q => fb.Holds 21 (stk q) ∧
        (scalar pub o v).Holds 21 (stk q) ∧ R q) h) Lvm.ASM.εS 0 0 :=
  (frobEndSpecB hst hcard sp hs o stk
    (fun q => (scalar pub o v).Holds 21 (stk q) ∧ R q) (fun q h => low q h.2)).mono
    (fun _ hd => Doomed.mono hd fun q ⟨⟨b,t,p⟩,ty,hr⟩ => ⟨recover sp o pub v (stk q) b t p ty,hr⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end Packed674.Unified.Terminal.Batch

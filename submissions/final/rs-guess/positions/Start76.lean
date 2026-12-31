import Template76
import LinkOpen76
import Product76
import DynamicMatrix76Ready

namespace Trial.Entry.Capture
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm.E2T Lvm6 Lvm6.V Lvm6.Tower32 Lvm.Typed
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty Lvm6.PhB Packed674 Packed674.Shared Packed674.Compact.Matrix
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra
open Packed674.Unified.Terminal Lvm.KSponge
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
noncomputable section

variable (q : Idx → E2) (f : ByteArray) (c : Digest) (x : Hdr)
local notation "z" => (stack q ∘ moved76)

def solves (es : List EntT) :=
  ZeroOnF (rawDelta (table es (view q f))) [] xVars

def recovered (es : List EntT) :=
  Sponge.valid q ∧ solves q f es ∧
  PrivateGrid.phi x (PrivateGrid.acc z).1 = (PrivateGrid.acc z).2 ∧
  c = stDigest (Sponge.rowState q 2487)

def startSpec76 (flag : Lvm6.V.flagB = true)
    (es : List EntT) (fit : Fits es)
    (products : solves q f es → ∀ r ∈ physical, satisfied (view q f) (DynamicMatrix.translate r)) :
    Spec (hiddenJoined es) (fun _ => ¬ recovered q f c x es)
      (fun p _ => p.ry.length = 21 ∧ ¬ pre q f c p) Params17BS.εIB_enn 0 0 := by
  let F := PrivateGrid.phi x
  let y := (PrivateGrid.acc z).2
  have linear : Algebra.Linear F := both_linear _ _ _ _
  refine (tableSpec (C := fun _ => (Set.univ : Set Unit)) es fit (fun _ => view q f)
    (fun _ => masks z leftBlocks) (fun _ => masks z rightBlocks)
    (fun _ => F) (fun _ => y) (fun _ => linear) (fun _ _ _ => rfl) (fun _ => by simp)
    (fun _ => c = stDigest (Sponge.rowState q 2487)) (fun _ => Sponge.spongeColumn q)
    (fun _ => Sponge.outWord q)).mono ?_ ?_ Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ hd _ _ h
    have e := Product.genuine q (Product.transfer q f (products h.2.2.1)) F linear
    rw [PrivateGrid.point_eq] at e
    exact hd ⟨⟨h.1,h.2.1⟩,h.2.2.1,e.symm.trans h.2.2.2.1,h.2.2.2.2⟩
  · intro p _ h
    obtain ⟨sp,hr,hg,hp,hw,hy,hd⟩ := h
    refine ⟨hr,?_⟩
    rintro ⟨o,rfl,_,a⟩
    have hs : PrivateGrid.Shape (decodeEnd o) := ⟨sp,hr,hg,hp,hw,hy⟩
    have op := LinkFold.open_link x flag q o hs a.2.2.1 a.2.1
    refine hd () (Set.mem_univ _) ⟨a.2.2.2.2,?_,?_,a.2.2.2.1⟩
    · unfold Ty.mleYE
      rw [hr]
      exact a.1.symm
    · exact opened_end (fun _ : Unit => z) (fun _ => F) (fun _ => y) _ () hr op

def front76 (flag : Lvm6.V.flagB = true)
    (t : Public.Checked) (a b : Array Nat)
    (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)
    (ly : DynamicMatrix.Child.Ready s t.val small a b) :
    let es := DynamicMatrix.entries76 t.val a b
    Spec (front es) (fun _ => ¬ recovered q f c x es) (fun e _ => ¬ post q f c e)
      Params17BS.εIB_enn 0 0 :=
  frontSpec q f c (startSpec76 q f c x flag _
    (DynamicMatrix.fits t.val (DynamicMatrix.checked_ok _ t.property).1 a b)
    (fun h => (DynamicMatrix.Child.ready_wiring s t.val small a b ly (view q f) h).2))

end
end Trial.Entry.Capture
